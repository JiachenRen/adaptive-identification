# Adaptive Identification with Restricted Binary Questions

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 2026

[Read the paper (PDF)](https://zenodo.org/records/25271985/files/adaptive-identification.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25271985](https://doi.org/10.5281/zenodo.25271985) · [Download v1.0.0](https://github.com/JiachenRen/adaptive-identification/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

How many adaptive yes-or-no questions identify one of $t$ candidates? After identifying complementary questions and including the constant class, let $M$ count the classes and let $D$ be their binary rank modulo constants. For a separating family the worst-case depth is at most $\min\{D,\log_2 t+D-\log_2 M+O(1)\}$.

> [!IMPORTANT]
> **Citation required.** If you use this work in research, a publication, a presentation or software, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25271985). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## Reading the proof

[Main theorem](supplement/outputs/adaptive-identification/adaptive-identification.tex#L138) · [Manuscript source](supplement/outputs/adaptive-identification/adaptive-identification.tex) · [Supplement guide](supplement/README.md) · [Verification log](supplement/outputs/adaptive-identification/verification.txt)

The [proof guide](supplement/outputs/adaptive-identification/README.md) lists the hypotheses for the finite decision-tree, projection and counting lemmas. The paper connects those results and applies them to storage when a later report restricts the record to an affine space.

## Reproduce the checks

Run the finite checks from the repository root with Python 3.9 or later and assertions enabled. They use the standard library. Compare the results with the [published output](supplement/outputs/adaptive-identification/README.md).

```sh
python -B -X utf8 supplement/outputs/adaptive-identification/checks.py
```

For the Lean proofs, use Python 3.9 or later, Lean 4.12.0 and a built [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0). To prepare Mathlib, run `lake exe cache get` in a checkout of that tag. From the repository root, replace the two paths below with absolute paths to the Lean executable and the Mathlib directory.

```sh
python -B -X utf8 supplement/outputs/adaptive-identification/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The [verification driver](supplement/outputs/adaptive-identification/verify.py) compiles the local modules and replays their proofs. Look for the following line in the output.

```text
Kernel replay passed for 38 theorems from 5 local modules.
```

## Verify the archive

The [release](https://github.com/JiachenRen/adaptive-identification/releases/tag/v1.0.0) includes the original Zenodo PDF and ZIP. All 13 files in [supplement/](supplement/) retain their archived paths and bytes. GitHub’s generated source archives also include the repository documentation.

Run `python -B scripts/verify.py` from the repository root to download both files from Zenodo, check their SHA-256 digests and compare every ZIP member with the checkout. The script writes no files. For an offline check, place `adaptive-identification.pdf` and `adaptive-identification-supplement.zip` in one directory and run `python -B scripts/verify.py --from-dir PATH` with that directory.

## Credit and licensing

Jiachen Ren (2026). *Adaptive Identification with Restricted Binary Questions*. Zenodo, preprint. [https://doi.org/10.5281/zenodo.25271985](https://doi.org/10.5281/zenodo.25271985) · [Citation metadata](CITATION.cff)

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.

The author’s text is licensed under [CC BY 4.0](LICENSE-CC-BY). When sharing it, credit Jiachen Ren, link the [source](https://doi.org/10.5281/zenodo.25271985) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes. The author’s code is licensed under the [Apache License 2.0](LICENSE). Retain applicable [notices](NOTICE) when redistributing it. Third-party material retains its own terms. The scholarly citation policy leaves the license terms unchanged.
