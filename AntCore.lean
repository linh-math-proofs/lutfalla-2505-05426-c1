module

public import Defs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strip machine for the generalised ant `LLR`

The ant `w = LLR` confined to the horizontal strip `ℤ × {0,1,2,3}` is modelled as a one-tape machine
whose tape symbols are the columns of the strip.  A configuration is written "ant-centric":
the column under the ant, the stream of columns to its left (nearest first) and the stream of
columns to its right (nearest first).

* `E L c R x y d` embeds such a zipper into a genuine `AntConfig`.
* `fstep` / `frun` run the machine on a *finite* window (lists of columns); `frun_reach` transfers a
  finite computation to every configuration that extends the window by arbitrary streams.
* `rule_right` / `rule_left` iterate a translation-periodic finite computation (a "shift rule")
  `k` times, for a symbolic `k`.
-/

namespace Lutfalla2505
namespace LLR

/-- The rule word `LLR`: colours `0`, `1` turn left and colour `2` turns right. -/
abbrev W : List Turn := [Turn.L, Turn.L, Turn.R]

/-- A column of the strip: the colours of rows `y = 0, 1, 2, 3`. -/
abbrev Col : Type := ℕ × ℕ × ℕ × ℕ

/-- A one-sided infinite sequence of columns. -/
abbrev Strm : Type := ℕ → Col

/-- Finite window: left columns (nearest first), current column, right columns (nearest first),
horizontal displacement, row, direction. -/
abbrev Cfg : Type := List Col × Col × List Col × ℤ × ℕ × Dir

/- Decidable equality of windows, built in small steps (the nested product instance is too large
for a single instance search). -/
instance instDecEqCol : DecidableEq Col := inferInstanceAs (DecidableEq (ℕ × ℕ × ℕ × ℕ))
instance instDecEqT3 : DecidableEq (ℤ × ℕ × Dir) := inferInstance
instance instDecEqT4 : DecidableEq (List Col × ℤ × ℕ × Dir) := inferInstance
instance instDecEqT5 : DecidableEq (Col × List Col × ℤ × ℕ × Dir) := inferInstance
instance instDecEqCfg : DecidableEq Cfg :=
  inferInstanceAs (DecidableEq (List Col × Col × List Col × ℤ × ℕ × Dir))

def cget (c : Col) (y : ℕ) : ℕ :=
  match y with
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2.1
  | _ => c.2.2.2

def cset (c : Col) (y v : ℕ) : Col :=
  match y with
  | 0 => (v, c.2.1, c.2.2.1, c.2.2.2)
  | 1 => (c.1, v, c.2.2.1, c.2.2.2)
  | 2 => (c.1, c.2.1, v, c.2.2.2)
  | _ => (c.1, c.2.1, c.2.2.1, v)

theorem cget_cset (c : Col) (y v y' : ℕ) (hy : y < 4) (hy' : y' < 4) :
    cget (cset c y v) y' = if y' = y then v else cget c y' := by
  have h : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  have h' : y' = 0 ∨ y' = 1 ∨ y' = 2 ∨ y' = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;> rfl

/-- Prepend one column to a stream. -/
def scons (a : Col) (S : Strm) : Strm
  | 0 => a
  | i + 1 => S i

/-- Prepend a list of columns to a stream. -/
def app : List Col → Strm → Strm
  | [], S => S
  | a :: l, S => scons a (app l S)

/-- `k` copies of the block `X`. -/
def rep (X : List Col) : ℕ → List Col
  | 0 => []
  | k + 1 => X ++ rep X k

theorem app_append (l₁ l₂ : List Col) (S : Strm) : app (l₁ ++ l₂) S = app l₁ (app l₂ S) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, app, ih]

theorem rep_comm (X : List Col) (k : ℕ) (S : Strm) :
    app (rep X k) (app X S) = app (rep X (k + 1)) S := by
  induction k with
  | zero => simp only [rep, app, List.append_nil]
  | succ k ih =>
    have e : rep X (k + 1 + 1) = X ++ rep X (k + 1) := rfl
    have e' : rep X (k + 1) = X ++ rep X k := rfl
    rw [e, app_append, ← ih, e', app_append]

/-- Colour `k mod 3` as an element of `Fin |LLR|`. -/
def tf (k : ℕ) : Fin W.length := ⟨k % 3, Nat.mod_lt _ (by decide)⟩

/-- Column at abscissa `i` of the zipper `(L, c, R)` whose current column sits at abscissa `x`. -/
def colAt (L : Strm) (c : Col) (R : Strm) (x i : ℤ) : Col :=
  if i = x then c else if x < i then R (i - x - 1).toNat else L (x - i - 1).toNat

/-- The grid whose strip rows `0..3` are given by the columns `G` and whose other cells are `0`. -/
def gridOf (G : ℤ → Col) : ℤ × ℤ → Fin W.length :=
  fun p => if 0 ≤ p.2 ∧ p.2 < 4 then tf (cget (G p.1) p.2.toNat) else tf 0

/-- Embedding of a zipper configuration into `AntConfig LLR`. -/
def E (L : Strm) (c : Col) (R : Strm) (x : ℤ) (y : ℕ) (d : Dir) : AntConfig W :=
  (gridOf (colAt L c R x), (x, (y : ℤ)), d)

theorem colAt_east (L : Strm) (c : Col) (R : Strm) (x : ℤ) (a : Col) :
    colAt (scons a L) c R (x + 1) = colAt L a (scons c R) x := by
  funext i
  unfold colAt
  by_cases h1 : i = x + 1
  · have e : (i - x - 1).toNat = 0 := by omega
    rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), e]
    rfl
  · by_cases h2 : i = x
    · have e : (x + 1 - i - 1).toNat = 0 := by omega
      rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_left h2, e]
      rfl
    · by_cases h3 : x < i
      · have e : (i - x - 1).toNat = (i - (x + 1) - 1).toNat + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left (by omega), ite_eq_right h2, ite_eq_left h3, e]
        rfl
      · have e : (x + 1 - i - 1).toNat = (x - i - 1).toNat + 1 := by omega
        rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h3, e]
        rfl

theorem colAt_west (L : Strm) (c : Col) (R : Strm) (x : ℤ) (a : Col) :
    colAt L a (scons c R) (x - 1) = colAt (scons a L) c R x := by
  have h := colAt_east L c R (x - 1) a
  rw [Int.sub_add_cancel] at h
  exact h.symm

theorem gridOf_at (L : Strm) (c : Col) (R : Strm) (x : ℤ) (y : ℕ) (hy : y < 4) :
    gridOf (colAt L c R x) (x, (y : ℤ)) = tf (cget c y) := by
  unfold gridOf colAt
  rw [ite_eq_left (by constructor <;> omega), ite_eq_left rfl]
  rfl

theorem gridOf_set (L : Strm) (c : Col) (R : Strm) (x : ℤ) (y v : ℕ) (hy : y < 4) :
    gridOf (colAt L (cset c y v) R x) =
      fun p => if p = (x, (y : ℤ)) then tf v else gridOf (colAt L c R x) p := by
  funext p
  obtain ⟨i, j⟩ := p
  unfold gridOf
  by_cases hj : 0 ≤ j ∧ j < 4
  · by_cases hi : i = x
    · subst hi
      have hc : ∀ c' : Col, colAt L c' R i i = c' := fun c' => by unfold colAt; rw [ite_eq_left rfl]
      simp only [ite_eq_left hj, hc]
      rw [cget_cset c y v j.toNat hy (by omega)]
      by_cases hjy : j = (y : ℤ)
      · have e : j.toNat = y := by omega
        rw [ite_eq_left e, ite_eq_left (by rw [hjy])]
      · have e : ¬ j.toNat = y := by omega
        have e' : ¬ ((i, j) : ℤ × ℤ) = (i, (y : ℤ)) := fun h => hjy (Prod.ext_iff.mp h).2
        rw [ite_eq_right e, ite_eq_right e']
    · have hc : ∀ c' : Col, colAt L c' R x i = colAt L c R x i := fun c' => by
        unfold colAt; rw [ite_eq_right hi, ite_eq_right hi]
      have e' : ¬ ((i, j) : ℤ × ℤ) = (x, (y : ℤ)) := fun h => hi (Prod.ext_iff.mp h).1
      simp only [ite_eq_left hj, hc, ite_eq_right e']
  · have e' : ¬ ((i, j) : ℤ × ℤ) = (x, (y : ℤ)) := fun h => hj (by
      have := (Prod.ext_iff.mp h).2
      simp only at this
      constructor <;> omega)
    simp only [ite_eq_right hj, ite_eq_right e']

theorem wget : ∀ i : Fin W.length, (W.get i = Turn.R) ↔ i.val = 2 := by decide

theorem turn_tf (k : ℕ) (d : Dir) :
    (if W.get (tf k) = Turn.R then turnRight d else turnLeft d) =
      if k % 3 = 2 then turnRight d else turnLeft d := by
  have h : (W.get (tf k) = Turn.R) ↔ k % 3 = 2 := wget (tf k)
  by_cases hk : k % 3 = 2
  · rw [ite_eq_left hk, ite_eq_left (h.mpr hk)]
  · rw [ite_eq_right hk, ite_eq_right (fun h' => hk (h.mp h'))]

/-- One step of the real ant on an embedded zipper. -/
theorem step_E (L : Strm) (c : Col) (R : Strm) (x : ℤ) (y : ℕ) (d : Dir) (hy : y < 4) :
    step W (E L c R x y d) =
      (gridOf (colAt L (cset c y ((cget c y + 1) % 3)) R x),
        (x + (dirVec (if cget c y % 3 = 2 then turnRight d else turnLeft d)).1,
          (y : ℤ) + (dirVec (if cget c y % 3 = 2 then turnRight d else turnLeft d)).2),
        if cget c y % 3 = 2 then turnRight d else turnLeft d) := by
  have hg := gridOf_at L c R x y hy
  have hstep : step W (E L c R x y d) =
      ((fun p => if p = (x, (y : ℤ)) then
            (⟨((gridOf (colAt L c R x) (x, (y : ℤ))).val + 1) % W.length,
              Nat.mod_lt _ (Nat.zero_lt_of_lt (gridOf (colAt L c R x) (x, (y : ℤ))).isLt)⟩ :
              Fin W.length)
          else gridOf (colAt L c R x) p),
        (x + (dirVec (if W.get (gridOf (colAt L c R x) (x, (y : ℤ))) = Turn.R
            then turnRight d else turnLeft d)).1,
          (y : ℤ) + (dirVec (if W.get (gridOf (colAt L c R x) (x, (y : ℤ))) = Turn.R
            then turnRight d else turnLeft d)).2),
        if W.get (gridOf (colAt L c R x) (x, (y : ℤ))) = Turn.R
          then turnRight d else turnLeft d) := rfl
  rw [hstep, gridOf_set L c R x y _ hy]
  simp only [hg, turn_tf]
  refine Prod.ext ?_ rfl
  funext p
  by_cases hp : p = (x, (y : ℤ))
  · simp only [ite_eq_left hp]
    apply Fin.ext
    show ((cget c y) % 3 + 1) % 3 = ((cget c y + 1) % 3) % 3
    omega
  · simp only [ite_eq_right hp]

/-- One step of the strip machine on a finite window; `none` if the ant would leave the window
(or the rows `0..3`). -/
def fstep : Cfg → Option Cfg
  | (l, c, r, x, y, d) =>
    if (if cget c y % 3 = 2 then turnRight d else turnLeft d) = 0 then
      (if y + 1 < 4 then some (l, cset c y ((cget c y + 1) % 3), r, x, y + 1, 0) else none)
    else if (if cget c y % 3 = 2 then turnRight d else turnLeft d) = 1 then
      (match r with
        | [] => none
        | c₂ :: r' => some (cset c y ((cget c y + 1) % 3) :: l, c₂, r', x + 1, y, 1))
    else if (if cget c y % 3 = 2 then turnRight d else turnLeft d) = 2 then
      (if 0 < y then some (l, cset c y ((cget c y + 1) % 3), r, x, y - 1, 2) else none)
    else
      (match l with
        | [] => none
        | c₂ :: l' => some (l', c₂, cset c y ((cget c y + 1) % 3) :: r, x - 1, y, 3))

/-- `t` steps of the strip machine on a finite window. -/
def frun : ℕ → Cfg → Option Cfg
  | 0, s => some s
  | t + 1, s =>
    match fstep s with
    | none => none
    | some s' => frun t s'

/-- Embedding of a finite window, extended by the streams `L`, `R` and translated by `x`. -/
def emb (s : Cfg) (L R : Strm) (x : ℤ) : AntConfig W :=
  E (app s.1 L) s.2.1 (app s.2.2.1 R) (x + s.2.2.2.1) s.2.2.2.2.1 s.2.2.2.2.2

theorem dir_cases (q : Dir) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  revert q; decide

theorem fstep_sound (s s' : Cfg) (h : fstep s = some s') (hy : s.2.2.2.2.1 < 4)
    (L R : Strm) (x : ℤ) :
    step W (emb s L R x) = emb s' L R x ∧ s'.2.2.2.2.1 < 4 := by
  obtain ⟨l, c, r, a, y, d⟩ := s
  simp only at hy
  unfold emb
  simp only
  rw [step_E _ _ _ _ _ _ hy]
  unfold fstep at h
  simp only at h
  generalize (if cget c y % 3 = 2 then turnRight d else turnLeft d) = q at h ⊢
  rcases dir_cases q with rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl] at h
    by_cases hy1 : y + 1 < 4
    · rw [ite_eq_left hy1] at h
      cases h
      refine ⟨?_, hy1⟩
      simp only [E, dirVec, ite_eq_left, Int.add_zero, Nat.cast_add, Nat.cast_one]
    · rw [ite_eq_right hy1] at h
      cases h
  · rw [ite_eq_right (by decide), ite_eq_left rfl] at h
    cases r with
    | nil => cases h
    | cons c₂ r' =>
      cases h
      refine ⟨?_, hy⟩
      have e : x + (a + 1) = x + a + 1 := by ring
      simp only [E, app]
      rw [e, colAt_east]
      simp only [dirVec]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      refine Prod.ext rfl ?_
      show (y : ℤ) + 0 = (y : ℤ)
      ring
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h
    by_cases hy1 : 0 < y
    · rw [ite_eq_left hy1] at h
      cases h
      refine ⟨?_, by show y - 1 < 4; omega⟩
      simp only [E, dirVec]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      refine Prod.ext ?_ ?_
      · show x + a + 0 = x + a
        ring
      · show (y : ℤ) + -1 = ((y - 1 : ℕ) : ℤ)
        omega
    · rw [ite_eq_right hy1] at h
      cases h
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    cases l with
    | nil => cases h
    | cons c₂ l' =>
      cases h
      refine ⟨?_, hy⟩
      have e : x + (a - 1) = x + a - 1 := by ring
      simp only [E, app]
      rw [e, colAt_west]
      simp only [dirVec]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      refine Prod.ext ?_ ?_
      · show x + a + -1 = x + a - 1
        ring
      · show (y : ℤ) + 0 = (y : ℤ)
        ring

/-- The ant is inside the strip `ℤ × {0,1,2,3}`. -/
def InStrip (C : AntConfig W) : Prop := 0 ≤ C.2.1.2 ∧ C.2.1.2 < 4

/-- `B` is reached from `A` after exactly `t` steps, and the ant stays in the strip meanwhile. -/
def Reach (t : ℕ) (A B : AntConfig W) : Prop :=
  orbit W A t = B ∧ ∀ s, s ≤ t → InStrip (orbit W A s)

theorem orbit_step (A : AntConfig W) (t : ℕ) : orbit W A (t + 1) = orbit W (step W A) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step W (orbit W A (t + 1)) = step W (orbit W (step W A) t)
    rw [ih]

theorem orbit_add (A : AntConfig W) (s t : ℕ) : orbit W A (s + t) = orbit W (orbit W A s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step W (orbit W A (s + t)) = step W (orbit W (orbit W A s) t)
    rw [ih]

theorem Reach.refl (A : AntConfig W) (h : InStrip A) : Reach 0 A A :=
  ⟨rfl, fun s hs => by
    have e : s = 0 := by omega
    subst e
    exact h⟩

theorem Reach.trans {s t : ℕ} {A B C : AntConfig W} (h₁ : Reach s A B) (h₂ : Reach t B C) :
    Reach (s + t) A C := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [orbit_add, h₁.1, h₂.1]
  · by_cases hus : u ≤ s
    · exact h₁.2 u hus
    · have e : u = s + (u - s) := by omega
      rw [e, orbit_add, h₁.1]
      exact h₂.2 (u - s) (by omega)

theorem Reach.step_left {t : ℕ} {A C : AntConfig W} (hA : InStrip A) (h : Reach t (step W A) C) :
    Reach (t + 1) A C := by
  have h1 : Reach 1 A (step W A) := by
    refine ⟨rfl, fun s hs => ?_⟩
    have e : s = 0 ∨ s = 1 := by omega
    rcases e with rfl | rfl
    · exact hA
    · exact h.2 0 (Nat.zero_le _)
  have h2 := h1.trans h
  rwa [Nat.add_comm] at h2

theorem Reach.x_cast {t : ℕ} {A : AntConfig W} {L : Strm} {c : Col} {R : Strm} {x x' : ℤ} {y : ℕ}
    {d : Dir} (h : Reach t A (E L c R x' y d)) (hx : x' = x) : Reach t A (E L c R x y d) :=
  hx ▸ h

theorem inStrip_emb (s : Cfg) (hy : s.2.2.2.2.1 < 4) (L R : Strm) (x : ℤ) :
    InStrip (emb s L R x) := by
  unfold InStrip emb E
  simp only
  constructor <;> omega

theorem frun_sound (t : ℕ) : ∀ (s s' : Cfg), frun t s = some s' → s.2.2.2.2.1 < 4 →
    ∀ (L R : Strm) (x : ℤ), Reach t (emb s L R x) (emb s' L R x) ∧ s'.2.2.2.2.1 < 4 := by
  induction t with
  | zero =>
    intro s s' h hy L R x
    have e : s = s' := by
      unfold frun at h
      exact Option.some.inj h
    subst e
    exact ⟨Reach.refl _ (inStrip_emb s hy L R x), hy⟩
  | succ t ih =>
    intro s s' h hy L R x
    unfold frun at h
    cases hfs : fstep s with
    | none => rw [hfs] at h; cases h
    | some s₁ =>
      rw [hfs] at h
      simp only at h
      obtain ⟨hst, hy₁⟩ := fstep_sound s s₁ hfs hy L R x
      obtain ⟨hr, hy'⟩ := ih s₁ s' h hy₁ L R x
      refine ⟨Reach.step_left (inStrip_emb s hy L R x) ?_, hy'⟩
      rw [hst]
      exact hr

/-- A finite computation of the strip machine lifts to every extension of its window. -/
theorem frun_reach {t : ℕ} {l : List Col} {c : Col} {r : List Col} {y : ℕ} {d : Dir}
    {l' : List Col} {c' : Col} {r' : List Col} {δ : ℤ} {y' : ℕ} {d' : Dir}
    (h : frun t (l, c, r, 0, y, d) = some (l', c', r', δ, y', d')) (hy : y < 4)
    (L R : Strm) (x : ℤ) :
    Reach t (E (app l L) c (app r R) x y d) (E (app l' L) c' (app r' R) (x + δ) y' d') := by
  have h1 := (frun_sound t _ _ h hy L R x).1
  unfold emb at h1
  simp only [Int.add_zero] at h1
  exact h1

/-- Shift rule, moving right: if on the window `A | c | B ++ X` the machine returns to the same
local state one block further right, leaving `Y` behind, then it crosses `k` copies of `X`. -/
theorem rule_right {τ : ℕ} {A : List Col} {c : Col} {B X Y : List Col} {y : ℕ} {d : Dir} {δ : ℤ}
    (h : frun τ (A, c, B ++ X, 0, y, d) = some (A ++ Y, c, B, δ, y, d)) (hy : y < 4) (k : ℕ) :
    ∀ (L R : Strm) (x : ℤ),
      Reach (τ * k) (E (app A L) c (app B (app (rep X k) R)) x y d)
        (E (app A (app (rep Y k) L)) c (app B R) (x + δ * k) y d) := by
  induction k with
  | zero =>
    intro L R x
    have e : x + δ * ((0 : ℕ) : ℤ) = x := by simp
    rw [e]
    exact Reach.refl _ ⟨by simp [E], by simp [E]; omega⟩
  | succ k ih =>
    intro L R x
    have h1 := frun_reach h hy L (app (rep X k) R) x
    have h2 := ih (app Y L) R (x + δ)
    rw [app_append] at h1
    rw [app_append] at h1
    rw [rep_comm] at h2
    have e : x + δ + δ * (k : ℤ) = x + δ * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h2
    have e' : rep X (k + 1) = X ++ rep X k := rfl
    rw [e', app_append]
    have h3 := h1.trans h2
    have e'' : τ + τ * k = τ * (k + 1) := by ring
    rw [e''] at h3
    exact h3

/-- Shift rule, moving left. -/
theorem rule_left {τ : ℕ} {A : List Col} {c : Col} {B X Y : List Col} {y : ℕ} {d : Dir} {δ : ℤ}
    (h : frun τ (B ++ X, c, A, 0, y, d) = some (B, c, A ++ Y, δ, y, d)) (hy : y < 4) (k : ℕ) :
    ∀ (L R : Strm) (x : ℤ),
      Reach (τ * k) (E (app B (app (rep X k) L)) c (app A R) x y d)
        (E (app B L) c (app A (app (rep Y k) R)) (x + δ * k) y d) := by
  induction k with
  | zero =>
    intro L R x
    have e : x + δ * ((0 : ℕ) : ℤ) = x := by simp
    rw [e]
    exact Reach.refl _ ⟨by simp [E], by simp [E]; omega⟩
  | succ k ih =>
    intro L R x
    have h1 := frun_reach h hy (app (rep X k) L) R x
    have h2 := ih L (app Y R) (x + δ)
    rw [app_append] at h1
    rw [app_append] at h1
    rw [rep_comm] at h2
    have e : x + δ + δ * (k : ℤ) = x + δ * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h2
    have e' : rep X (k + 1) = X ++ rep X k := rfl
    rw [e', app_append]
    have h3 := h1.trans h2
    have e'' : τ + τ * k = τ * (k + 1) := by ring
    rw [e''] at h3
    exact h3

/-- A stream of period 4. -/
def cyc4 (a b c d : Col) : Strm
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | i + 4 => cyc4 a b c d i

theorem cyc4_unroll (a b c d : Col) : cyc4 a b c d = app [a, b, c, d] (cyc4 a b c d) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | j + 4 => rfl

end LLR
end Lutfalla2505

end
