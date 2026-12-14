# Review guide: Recurrent sets of generalised Langton's ants can be horizontal strips

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24962953](https://doi.org/10.5281/zenodo.24962953)
- **Source problem:** [arXiv:2505.05426](https://arxiv.org/abs/2505.05426)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 183 | `54b474123ba9a936ee086166fed65735a9ed6dfee1deba8d3c1fa23e86cdd055` |
| [`Defs.lean`](Defs.lean) | 115 | `42b44568b2bf8759609eb4094ad429acf642722a26b4fdb1b5fe4c24a51af743` |
| [`comparator.json`](comparator.json) | 15 | `fb5c17720d6a5a6b7903cf5917bcd308cfc4b29fca0b4cf6788debc204714331` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Lutfalla2505.main_target`
- **Exported answer/definition(s):** `Lutfalla2505.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace Lutfalla2505

/-- Alphabet `{L, R}` of turn letters for generalised Langton's ants (`arXiv:2505.05426v1`,
Section 2.1, p. 2), encoded on `Bool` (`L = false`, `R = true`). -/
abbrev Turn : Type := Bool

/-- Counterclockwise turn letter `L`. -/
abbrev Turn.L : Turn := false

/-- Clockwise turn letter `R`. -/
abbrev Turn.R : Turn := true

/-- Set `Q = {↑, →, ↓, ←}` of cardinal ant directions (`arXiv:2505.05426v1`, Definition 1, p. 3),
encoded on `Fin 4` (`0 = north`, `1 = east`, `2 = south`, `3 = west`). -/
abbrev Dir : Type := Fin 4

/-- North direction `↑ = (0, 1)`. -/
abbrev Dir.north : Dir := 0

/-- East direction `→ = (1, 0)`. -/
abbrev Dir.east : Dir := 1

/-- South direction `↓ = (0, -1)`. -/
abbrev Dir.south : Dir := 2

/-- West direction `← = (-1, 0)`. -/
abbrev Dir.west : Dir := 3

/-- Unit lattice step vector `q ∈ {(0, 1), (1, 0), (0, -1), (-1, 0)}` corresponding to direction `q`
(`arXiv:2505.05426v1`, Definition 1, p. 3). -/
def dirVec (q : Dir) : ℤ × ℤ :=
  if q = 0 then (0, 1)
  else if q = 1 then (1, 0)
  else if q = 2 then (0, -1)
  else (-1, 0)

/-- Counterclockwise (`90°` positive) turn `t⟲` on `Q` (`arXiv:2505.05426v1`, Definition 1, p. 3:
`t⟲(↑) = ←`). -/
def turnLeft (q : Dir) : Dir :=
  if q = 0 then 3
  else if q = 3 then 2
  else if q = 2 then 1
  else 0

/-- Clockwise (`90°` negative) turn `t⟳` on `Q` (`arXiv:2505.05426v1`, Definition 1, p. 3:
`t⟳(↓) = ←`). -/
def turnRight (q : Dir) : Dir :=
  if q = 0 then 1
  else if q = 1 then 2
  else if q = 2 then 3
  else 0

/-- Non-trivial generalised ant rule word `w ∈ {L, R}*` (`arXiv:2505.05426v1`, Section 2.1 &
Section 5; Gajardo–Lutfalla–Rao, *Natural Computing* 24 (2025), Section 2, p. 3): `w` contains at
least one `L` and at least one `R` (so `w.length ≥ 2`). -/
def IsNonTrivial (w : List Turn) : Prop :=
  Turn.L ∈ w ∧ Turn.R ∈ w

/-- Ant configuration `(c, (i, j), q)` for rule word `w` (`arXiv:2505.05426v1`, Definition 2, p. 3):
`C.1 : ℤ × ℤ → Fin w.length` is the grid configuration, `C.2.1 : ℤ × ℤ` is the ant position, and
`C.2.2 : Dir` is the ant direction (internal state). -/
abbrev AntConfig (w : List Turn) : Type :=
  (ℤ × ℤ → Fin w.length) × (ℤ × ℤ) × Dir

/-- Grid state assignment `c ∈ {0, …, |w| - 1}^{ℤ²}` of an ant configuration `C`. -/
abbrev AntConfig.grid {w : List Turn} (C : AntConfig w) : ℤ × ℤ → Fin w.length := C.1

/-- Lattice coordinates `(i, j) ∈ ℤ²` of the ant in configuration `C`. -/
abbrev AntConfig.pos {w : List Turn} (C : AntConfig w) : ℤ × ℤ := C.2.1

/-- Cardinal direction `q ∈ Q` of the ant in configuration `C`. -/
abbrev AntConfig.dir {w : List Turn} (C : AntConfig w) : Dir := C.2.2

/-- Single transition step `T_w` of the generalised ant with rule word `w` (`arXiv:2505.05426v1`,
Definition 2, p. 3): denoting `k = grid pos`, turn clockwise if `w_k = R` and counterclockwise
otherwise, move to `pos + q'`, and update `grid pos` to `(k + 1) mod |w|`. -/
def step (w : List Turn) (C : AntConfig w) : AntConfig w :=
  let k : Fin w.length := C.1 C.2.1
  let q' : Dir := if w.get k = Turn.R then turnRight C.2.2 else turnLeft C.2.2
  let k' : Fin w.length := ⟨(k.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  (fun p ↦ if p = C.2.1 then k' else C.1 p,
   (C.2.1.1 + (dirVec q').1, C.2.1.2 + (dirVec q').2),
   q')

/-- Configuration `T_w^n(C)` reached after `n` steps of ant `w` starting from `C`. -/
def orbit (w : List Turn) (C : AntConfig w) (n : ℕ) : AntConfig w :=
  @Nat.rec (fun (_t : ℕ) ↦ AntConfig w) C (fun (_t : ℕ) (acc : AntConfig w) ↦ step w acc) n

/-- Set `Rec_{w, C} ⊆ ℤ²` of lattice positions visited infinitely many times along the trajectory of
ant `w` from initial configuration `C` (`arXiv:2505.05426v1`, Section 5, Conjecture 1, p. 9). -/
def recurrentSet (w : List Turn) (C : AntConfig w) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (orbit w C n).2.1 = p}

/-- `0`-uniform initial configuration at `(0, 0)` facing `north` for any non-empty rule word `w`. -/
def zeroConfig (w : List Turn) (hw : 0 < w.length) : AntConfig w :=
  (fun (_p : ℤ × ℤ) ↦ ⟨0, hw⟩, (0, 0), Dir.north)

/-- Conjecture 1 of Victor Lutfalla (`arXiv:2505.05426v1`, Section 5, PDF p. 9): for any
non-trivial ant `w` and any initial configuration `C`, the set `Rec_{w, C} ⊆ ℤ²` of positions
visited infinitely many times is either `∅` or `ℤ²` (`Set.univ`). -/
def RecurrentDichotomyConjecture : Prop :=
  ∀ (w : List Turn), IsNonTrivial w → ∀ (C : AntConfig w),
    recurrentSet w C = ∅ ∨ recurrentSet w C = Set.univ

/-- Sanity anchor 1 (Source Definition 1, p. 3): `t⟲(↑) = ← = t⟳(↓)` and `t⟲`, `t⟳` are mutual
inverses on `Q`. -/
theorem sanity_turn_inverses_and_display :
    turnLeft Dir.north = Dir.west ∧
      turnRight Dir.south = Dir.west ∧
      (∀ q : Dir, turnLeft (turnRight q) = q ∧ turnRight (turnLeft q) = q) := by
  sorry

/-- Sanity anchor 2 (Gajardo–Lutfalla–Rao 2025, Section 2, p. 3): reversibility of generalised ants
— for every rule word `w`, the transition function `T_w` (`step w`) is bijective. -/
theorem sanity_step_bijective (w : List Turn) : Function.Bijective (step w) := by
  sorry

/-- Sanity anchor 3 (Section 5, p. 9): `p ∈ recurrentSet w C` is equivalent to Mathlib's
`Set.Infinite` on the set of visit times `{n : ℕ | (orbit w C n).2.1 = p}`. -/
theorem sanity_recurrentSet_iff_infinite (w : List Turn) (C : AntConfig w) (p : ℤ × ℤ) :
    p ∈ recurrentSet w C ↔ {n : ℕ | (orbit w C n).2.1 = p}.Infinite := by
  sorry

/-- Sanity anchor 4 (Source Definition 3, pp. 3–4): any trajectory that eventually enters a highway
of period `period > 0` and non-zero drift `drift ≠ (0, 0)` has `recurrentSet w C = ∅`. -/
theorem sanity_highway_recurrent_empty (w : List Turn) (C : AntConfig w)
    (N₀ period : ℕ) (drift : ℤ × ℤ) (hper : 0 < period) (hdrift : drift ≠ (0, 0))
    (hhigh : ∀ i : ℕ, N₀ ≤ i →
      (orbit w C (i + period)).2.1 =
        ((orbit w C i).2.1.1 + drift.1, (orbit w C i).2.1.2 + drift.2)) :
    recurrentSet w C = ∅ := by
  sorry

/-- Sanity anchor 5 (Gajardo–Lutfalla–Rao 2025, Section 2, p. 3 — necessity of `IsNonTrivial w`):
the trivial ant `w = [L, L]` (`¬ IsNonTrivial [L, L]`) starting from the `0`-uniform configuration
has a proper non-empty recurrent set containing `(0, 0)` and omitting `(1, 0)`. -/
theorem sanity_trivial_LL_proper_recurrent :
    let w : List Turn := [Turn.L, Turn.L]
    let C₀ : AntConfig w := zeroConfig w (Nat.zero_lt_succ 1)
    ¬ IsNonTrivial w ∧
      (0, 0) ∈ recurrentSet w C₀ ∧
      (1, 0) ∉ recurrentSet w C₀ := by
  sorry

/-- Sanity anchor 6 (Troubetzkoy's No-Corner Theorem; Gajardo–Lutfalla–Rao 2025, Section 2, p. 3 &
Gajardo–Moreira–Goles 2002, Section 1.2): for every non-trivial ant `w` and every initial
configuration `C`, `recurrentSet w C` has no corners — every recurrent cell `(x, y)` has either
both horizontal neighbours or both vertical neighbours in `recurrentSet w C`. -/
theorem sanity_recurrentSet_no_corners (w : List Turn) (hw : IsNonTrivial w)
    (C : AntConfig w) (x y : ℤ) (hxy : (x, y) ∈ recurrentSet w C) :
    ((x - 1, y) ∈ recurrentSet w C ∧ (x + 1, y) ∈ recurrentSet w C) ∨
      ((x, y - 1) ∈ recurrentSet w C ∧ (x, y + 1) ∈ recurrentSet w C) := by
  sorry

/-- Sanity anchor 7 (Bunimovich–Troubetzkoy Unboundedness Theorem `[BT92]`, cited in
`arXiv:2505.05426v1`, Section 2.2, p. 5): for every non-trivial ant `w` and every initial
configuration `C`, the set of visited lattice positions is infinite. -/
theorem sanity_orbit_unbounded (w : List Turn) (hw : IsNonTrivial w) (C : AntConfig w) :
    {p : ℤ × ℤ | ∃ n : ℕ, (orbit w C n).2.1 = p}.Infinite := by
  sorry

/-- Open truth polarity of `RecurrentDichotomyConjecture` (Conjecture 1): `true` if `Rec_{w, C}` is
always `∅` or `ℤ²` for every non-trivial ant `w` and every initial configuration `C`; `false` if a
non-trivial ant `w` and initial configuration `C` admit a proper non-empty recurrent set. -/
def answer : Bool := sorry

/-- Main target: settle Conjecture 1 of Victor Lutfalla (`arXiv:2505.05426v1`, Section 5, PDF p. 9)
either affirmatively (`answer = true`) or negatively (`answer = false`). -/
theorem main_target :
    if answer then RecurrentDichotomyConjecture else ¬ RecurrentDichotomyConjecture := by
  sorry

end Lutfalla2505

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ¬ RecurrentDichotomyConjecture (with answer := false), showing that for the non-trivial generalised ant w = LLR and the explicit configuration Cstar, the ant never leaves the four-row horizontal strip Z x {0, 1, 2, 3} and visits (0, 0) infinitely often, so (0, 0) ∈ recurrentSet LLR Cstar and (0, -1) ∉ recurrentSet LLR Cstar. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** Theorem 1 (refutation of Conjecture 1 by the ant w = LLR from C^*: the ant remains in Z x {0, 1, 2, 3} forever and visits (0, 0) infinitely often, proved via Proposition 4 and Lemma 5) is fully mechanized in Lean 4 using only standard axioms (Defs.lean, AntCore.lean, Solution.lean). Theorem 2 (the full equality Rec_{LLR,C^*} = Z x {0, 1, 2, 3} via the parity lemma) and Theorem 3 (the classical Langton's ant w = LR counterexample with Rec_{LR,D^*} = Z x {1, 2}) are proved in the Research Note and are not formalized in Lean.
- **Statement divergences from source paper:** None; formalizes verbatim Conjecture 1 of Victor Lutfalla (arXiv:2505.05426v1, Section 5, p. 9) and refutes it via Theorem 1 (w = LLR from C^*).

## 3. Proof architecture and module map

Defs.lean defines generalised Langton's ant configurations, step/orbit dynamics, recurrentSet, and RecurrentDichotomyConjecture (matching Challenge.lean). AntCore.lean models the LLR ant confined to the four-row strip Z x {0, 1, 2, 3} as an ant-centric column-zipper machine, proves the finite-window transfer lemma frun_reach, and proves the shift rules rule_right and rule_left for iterating sweeps symbolically k times. Solution.lean defines Cstar and the checkpoints CCg m, verifies the 353-step initial run (ini1-ini3) and the 17-segment induction step C_m -> C_{m+1} (9 finite kernel evaluations and 8 shift-rule sweeps) via decide +kernel, deduces inStrip_all and origin_recurrent, and concludes ¬ RecurrentDichotomyConjecture (Lutfalla2505.main_target with answer := false).

Total Lean source: **4 modules** (**1,103 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`AntCore.lean`](AntCore.lean) | 480 | Strip machine for the generalised ant `LLR` — `W` (L27), `Col` (L30), `Strm` (L33), `Cfg` (L37), `cget` (L48), `cset` (L55), +37 more |
| [`Challenge.lean`](Challenge.lean) | 183 | `Turn` (L13), `Turn.L` (L16), `Turn.R` (L19), `Dir` (L23), `Dir.north` (L26), `Dir.east` (L29), +24 more |
| [`Defs.lean`](Defs.lean) | 115 | `Turn` (L13), `Turn.L` (L16), `Turn.R` (L19), `Dir` (L23), `Dir.north` (L26), `Dir.east` (L29), +15 more |
| [`Solution.lean`](Solution.lean) | 325 | Conjecture 1 of arXiv:2505.05426 is false (`w = LLR`) — `tailL` (L31), `tailR` (L34), `PL2` (L37), `PR2` (L40), `unrollL` (L42), `unrollR` (L46), +37 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=4 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Lutfalla2505.main_target'
```
