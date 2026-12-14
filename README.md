# Recurrent sets of generalised Langton's ants can be horizontal strips

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24962953](https://doi.org/10.5281/zenodo.24962953)  
**Source Problem:** [arXiv:2505.05426](https://arxiv.org/abs/2505.05426)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Lutfalla has conjectured that for every non-trivial generalised Langton's ant w and for every initial configuration C, the set Rec(w, C) of cells that are visited infinitely often is empty or equal to Z^2. We exhibit initial configurations for which Rec(w, C) is a horizontal strip: the four rows y = 0, 1, 2, 3 in the case of the ant LLR, and the two rows y = 1, 2 in the case of the original ant LR. In both cases the ant oscillates between two receding frontiers and the proof proceeds by induction on the oscillation period, resting on a finite number of explicit finite calculations. In addition to the self-contained proof in the note, the refutation of the conjecture by the ant LLR (from the stated configuration it never leaves four rows and returns to the cell (0, 0) infinitely often) is machine-checked in Lean 4 using only standard axioms; the determination of the full recurrent set for LLR and the result for LR are proved in the note and are not part of the formalization.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 4 Lean modules (1,103 lines total), including the 183-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (183 lines, SHA-256 `54b474123ba9a936…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Lutfalla2505.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Lutfalla2505.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Lutfalla2505.Turn` | Turn alphabet {L, R} (Turn.L = false, Turn.R = true) |
| `Lutfalla2505.Dir` | Cardinal ant directions Q = {north, east, south, west} encoded as Fin 4 |
| `Lutfalla2505.IsNonTrivial` | Non-trivial rule word w containing both L and R |
| `Lutfalla2505.AntConfig` | Ant configuration C = (c, (i, j), q) on Z^2 |
| `Lutfalla2505.step` | Single transition step T_w of the generalised ant with rule word w |
| `Lutfalla2505.orbit` | n-fold iterate T_w^n(C) of the ant transition |
| `Lutfalla2505.recurrentSet` | Recurrent set Rec_{w,C} ⊆ Z^2 of cells visited infinitely often along the orbit |
| `Lutfalla2505.RecurrentDichotomyConjecture` | Conjecture 1 of arXiv:2505.05426v1: for all non-trivial w and all C, Rec_{w,C} = ∅ or Rec_{w,C} = Z^2 |
| `Lutfalla2505.LLR.Cstar` | Explicit initial configuration C^* for w = LLR (Section 2) |
| `Lutfalla2505.LLR.CCg` | Checkpoint configuration C_m with m left and m + 1 right period-8 bulk blocks (Section 2) |
| `Lutfalla2505.LLR.rule_right` | Shift rule (Lemma 5) iterating an outward/inward sweep across k right bulk blocks |
| `Lutfalla2505.LLR.rule_left` | Shift rule (Lemma 5) iterating an outward/inward sweep across k left bulk blocks |
| `Lutfalla2505.LLR.reach_all` | Proposition 4: orbit from C^* reaches every checkpoint C_m while staying inside Z x {0, 1, 2, 3} |
| `Lutfalla2505.main_target` | Theorem 1: negative resolution of Conjecture 1 (¬ RecurrentDichotomyConjecture with answer := false) |

**Scope:** Proves ¬ RecurrentDichotomyConjecture (with answer := false), showing that for the non-trivial generalised ant w = LLR and the explicit configuration Cstar, the ant never leaves the four-row horizontal strip Z x {0, 1, 2, 3} and visits (0, 0) infinitely often, so (0, 0) ∈ recurrentSet LLR Cstar and (0, -1) ∉ recurrentSet LLR Cstar. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** Theorem 1 (refutation of Conjecture 1 by the ant w = LLR from C^*: the ant remains in Z x {0, 1, 2, 3} forever and visits (0, 0) infinitely often, proved via Proposition 4 and Lemma 5) is fully mechanized in Lean 4 using only standard axioms (Defs.lean, AntCore.lean, Solution.lean). Theorem 2 (the full equality Rec_{LLR,C^*} = Z x {0, 1, 2, 3} via the parity lemma) and Theorem 3 (the classical Langton's ant w = LR counterexample with Rec_{LR,D^*} = Z x {1, 2}) are proved in the Research Note and are not formalized in Lean.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=4 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `54b474123ba9a936…`, `Defs.lean` `42b44568b2bf8759…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/lutfalla-2505-05426-c1
cd lutfalla-2505-05426-c1
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Lutfalla2505.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`proof-overview.pdf`](proof-overview.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`AntCore.lean`](AntCore.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_lutfalla_2505_05426_c1,
  author       = {Linh V. H. Le},
  title        = {Recurrent sets of generalised Langton's ants can be horizontal strips},
  year         = {2026},
  doi          = {10.5281/zenodo.24962953},
  url          = {https://doi.org/10.5281/zenodo.24962953}
}
```
