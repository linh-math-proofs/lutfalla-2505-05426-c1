# Recurrent sets of generalised Langton's ants can be horizontal strips

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2505.05426](https://arxiv.org/abs/2505.05426)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Lutfalla has conjectured that for every non-trivial generalised Langton's ant $w$ and for every initial configuration $C$, the set $\Rec_{w,C}$ of cells that are visited infinitely often is empty or equal to $\Z^2$. We exhibit initial configurations for which $\Rec_{w,C}$ is a horizontal strip: $\Z\times\{0,1,2,3\}$ in the case of the ant $LLR$, and $\Z\times\{1,2\}$ in the case of the original ant $LR$. In both cases the ant oscillates between t

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 4 Lean modules (1,103 lines total), including the 183-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (183 lines, SHA-256 `54b474123ba9a936…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Lutfalla2505.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Lutfalla2505.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=4 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `54b474123ba9a936…`, `Defs.lean` `42b44568b2bf8759…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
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
  url          = {https://github.com/linh-math-proofs/lutfalla-2505-05426-c1}
}
```
