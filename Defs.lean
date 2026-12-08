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

end Lutfalla2505

end
