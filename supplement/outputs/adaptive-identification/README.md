# Adaptive Identification with Restricted Binary Questions

Jiachen Ren · Southwest Petroleum University, China

## Reproducing the checks

Use Python 3.9 or later with assertions enabled. For Lean, use version 4.12.0 and a built mathlib4 checkout at tag v4.12.0 with its matching dependencies. In a new checkout of that tag, run `lake exe cache get` or build the imports with `lake build`. The driver reads prebuilt library files from `.lake`. It uses a new temporary directory for the five local modules and does not fetch packages.

Run from the extracted supplement directory or from `anc/` in the arXiv source distribution.

```text
python -B -X utf8 outputs/adaptive-identification/checks.py
python -B -X utf8 outputs/adaptive-identification/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The file `verification.txt` records the compiler version, selected definitions, full types and axiom checks for 28 named results. The shared driver `outputs/carry-scaling-audit/Replay.lean` replays each local theorem against the Lean kernel. The recorded run reports 38 theorem declarations including generated ones. Imported libraries are trusted. The transitive proof dependencies use only `propext`, `Classical.choice` and `Quot.sound`. The six unsafe compiler placeholders reported separately are outside the proofs. These counts measure declarations, not the fraction of the article formalized.

## Which arguments Lean checks

Read the hypotheses in `verification.txt` alongside the following guide. The paper supplies the complete mathematical proofs. No Lean declaration asserts an entire asymptotic theorem from the paper.

| Paper | Formal statements | What the application supplies |
| --- | --- | --- |
| Lemma 2 | In `Pub37Tree.lean`, `ReadTree.Can` describes a tree with a separate subtree for each reply. `restrict`, `hard_child`, `basis`, `pad` and `project` prove the depth transfers. `Paired.pair_count` in `Pub37Paired.lean` counts paired and unpaired fibers. | The identification of affine forms with tests, the restriction map with its two-element fibers, the simulation of projected questions and a list of at most D − r additional tests that separates each fiber. |
| Lemma 3 and Theorem 1, §§4.1–4.2 | `Paired.choose_lift` selects a maximizer. Under the XOR and pairing laws, `annihilator` forces the common zero direction to vanish. `injects` separates points whose difference misses the selected lift. `lift_ratio` gives the strict deficit for k = j + 1. `best_mean` and `crossing` transfer a mean bound and a deficit off the difference set to a pair count. | Orthogonality, the density recurrence, finite extremal choices, basis dimensions, uniformity and sizes of pattern fibers, the comparison to a quotient when the lift is absent, and the k = 0 case. The pair count uses the two sides of the distinguished cut. |
| Theorem 1, §§4.3–4.4 | In `Pub37Energy.lean`, `Energy.large` excludes a large low-overlap family under the minority and slope bounds. `energy` then gives the cubic energy estimate. | The second extremal choice, projected entropy bound and its specialization to the minority hypothesis. The two external additive theorems and the final projection are applied in the article. |
| Proposition 4 and Theorem 5 | In `Pub37Count.lean`, `ListCount.orientations` and `alphabet` count both polarities and all ordered words over a varying alphabet given an injective encoding. `cost` drops the dimension correction for p ≤ 1 and D ≤ d. `avoid` gives one seed avoiding a finite family with sufficiently small total bad count. | Affine rank and kernel arguments, the connection between bad lists and recovery, injectivity for sorted records, agreement probabilities, strict slack and limits. |
| Theorem 6 | `ReadTree.path` extracts distinguishing addresses along one path. `blocks` gives the sum of the block dimensions as a lower bound under a pair realization hypothesis and the block cardinalities. | Lemmas 7 and 8, the common-center construction, splitting the dimensions and the realization of pairs by one flat or by two intersecting flats. The theorem compares additional rates at a common linear budget. |
| Theorem 9 and Lemma 10 | `Energy.repeated` sums the code inequalities over disjoint bases. `ListCount.quadratic` converts the rate and color inequalities to a quadratic split. `ReadTree.reciprocal`, `greedy` and `separates` yield a depth budget given a sufficiently balanced split on each large surviving subset and separation on smaller ones. | Row bases, the prefix code and its entropy bound, simultaneous coloring, the parameter substitution and limits. |
| Theorem 11 | In `Pub37Puncture.lean`, `Puncture.kernel` identifies the two words killed by deleting a minimal support. `preserve` allows merged differences while keeping them nonzero and lifting hitting sets. `decompose` writes a light support as disjoint prescribed supports given closure under nested subtraction and the stopping rule. | The several-center bound, weighted selection, dimension counts, real interpolation, entropy on deleted positions, histogram counting and the final linear map. |
| Corollary 12 | Written proof. | Bounded independence and linear uniform output families from Brehm, Ishai and Resch. Circuit sizes include selection of addresses. Design time and constants as d grows are unrestricted. |

## Finite diagnostics

The program uses exact integer arithmetic. It enumerates all nonempty lists and all spanning sets of binary forms containing zero in dimension three. On the three- and four-bit cubes it checks fixed and adaptive depth, the column count and successive row bases. It also tests the local flat estimates, distinguishes fixed pairs from a path through a center in two blocks, and explores every legal minimal-support deletion in the tested three-dimensional systems. Empirical ratios on these cubes are diagnostics only.

```text
Projections {'systems': 23460, 'patterns': 518160, 'missing': 71680, 'maximizers': 896}
List count 3 {'lists': 255, 'alphabets': 139, 'bad_list_thresholds': 763, 'fixed_full_rank': 223, 'bases': 362}
List count 4 {'lists': 65535, 'alphabets': 46331, 'bad_list_thresholds': 241208, 'fixed_full_rank': 53999, 'bases': 132892}
Flat cases 512
Block cases and cheaper center paths (1764, 1620)
Support deletion {'systems': 2032, 'states': 9028, 'merges': 4284, 'deletions': 9126, 'stops': 5777}
```
