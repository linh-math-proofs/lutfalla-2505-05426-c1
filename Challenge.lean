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
