"""Fresh build, transitive axiom check and kernel replay for the PUB37 supplement."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KEYS = [
    'ListCount.orientations',
    'ListCount.alphabet',
    'ListCount.avoid',
    'ListCount.cost',
    'ListCount.quadratic',
    'Energy.large',
    'Energy.energy',
    'Energy.repeated',
    'Paired.choose_lift',
    'Paired.annihilator',
    'Paired.injects',
    'Paired.lift_ratio',
    'Paired.crossing',
    'Paired.best_mean',
    'Paired.pair_count',
    'Puncture.kernel',
    'Puncture.preserve',
    'Puncture.decompose',
    'ReadTree.restrict',
    'ReadTree.hard_child',
    'ReadTree.basis',
    'ReadTree.pad',
    'ReadTree.project',
    'ReadTree.separates',
    'ReadTree.reciprocal',
    'ReadTree.greedy',
    'ReadTree.path',
    'ReadTree.blocks'
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = """
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option pp.proofs false
#print Paired.zeros
#print Paired.agrees
#print ReadTree.side
#print ReadTree.Can
run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  let mut total := 0
  let mut compiled := 0
  let mods : Array String := @MODULES@
  for md in mods do
    let some idx := env.getModuleIdx? md.toName | throwError "missing {md}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing {md}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      match ci with
      | .axiomInfo _ =>
        if !ci.isUnsafe then throwError "local assumption {n}"
        compiled := compiled + 1
      | .thmInfo _ =>
        let (_, next) := ((CollectAxioms.collect n).run env).run closure
        closure := next
        total := total + 1
      | _ => pure ()
  IO.println ("Compiler-only unsafe placeholders outside proofs " ++ toString compiled)
  IO.println ("Theorem declarations including generated ones " ++ toString total)
  IO.println ("Transitive axioms " ++ (toJson (closure.axioms.toList.map Name.toString)).compress)
"""


def require(p, why):
    if not p:
        raise RuntimeError(why)


def verify(build, lean, mathlib, replay, record=print):
    lake = mathlib.resolve() / ".lake"
    libs = [lake / "build/lib"]
    libs += [p / ".lake/build/lib" for p in sorted((lake / "packages").iterdir()) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build] + libs)), LEAN_NUM_THREADS="4")

    def run(*args):
        cmd = [str(lean.resolve())] + list(map(str, args))
        p = subprocess.run(cmd, env=env, cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = p.stdout.decode("utf8", "replace").strip()
        require(not p.returncode and "sorryAx" not in out and "warning:" not in out, out or cmd)
        return out

    version = run("--version")
    require("version 4.12.0," in version, version)
    record(version)
    files = {p.stem: p for p in sorted(HERE.glob("Pub37*.lean"))}
    require(set(files) == {'Pub37Energy', 'Pub37Count', 'Pub37Paired', 'Pub37Tree', 'Pub37Puncture'},
            "Unexpected set of proof modules")
    deps, raw = {}, {}
    for name, path in files.items():
        raw[name] = src = path.read_text(encoding="utf8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", src), name)
        imports = re.findall(r"^import\s+([\w.]+)$", src, re.M)
        require(all(n in files or n.startswith("Mathlib.") for n in imports), name)
        deps[name] = [n for n in imports if n in files]
    done = []
    while len(done) < len(files):
        ready = [n for n in files if n not in done and all(d in done for d in deps[n])]
        require(ready, "cyclic or missing imports")
        for name in ready:
            dest = build / (name + ".olean")
            require(not dest.exists(), "Build directory must be fresh")
            out = run("--root=" + str(HERE), "-o", dest, files[name])
            require(not out, out)
            done.append(name)
            record("Compiled " + name)
    probe = build / "Audit.lean"
    probe.write_text("".join("import " + n + "\n" for n in done)
                     + AUDIT.replace("@MODULES@", "#" + json.dumps(done))
                     + "".join(f"#check {k}\n#print axioms {k}\n" for k in KEYS),
                     encoding="utf8")
    audit = run(probe)
    reports = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)", audit, re.M)
    require(reports == KEYS, reports)
    axs = json.loads(re.search(r"^Transitive axioms (.+)$", audit, re.M)[1])
    require(set(axs) <= ALLOWED, axs)
    total = int(re.search(r"^Theorem declarations including generated ones (\d+)", audit, re.M)[1])
    record(audit)
    result = run("--run", replay.resolve(), *done)
    require(result == f"Kernel replay passed for {total} theorems from {len(done)} local modules.", result)
    require(all(p.read_text(encoding="utf8") == raw[n] for n, p in files.items()), "Source changed during build")
    record(result)
    record("Checked finite decision trees, paired lifts, the frequency and energy "
           "bounds, alphabet counting, the block charge, greedy depth and support deletion. "
           "See README.md for assumptions and the remaining written arguments.")
    return deps


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mathlib", type=Path, default=ROOT/"work/m")
    ap.add_argument("--lean", type=Path, default=ROOT/"work/lean-4.12.0-windows/bin/lean.exe")
    driver = HERE/"Replay.lean"
    if not driver.is_file():
        driver = HERE.parent/"carry-scaling-audit/Replay.lean"
    ap.add_argument("--replay", type=Path, default=driver)
    args = ap.parse_args()
    with TemporaryDirectory(prefix="pub37-") as fresh:
        verify(Path(fresh), args.lean, args.mathlib, args.replay)
