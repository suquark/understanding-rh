module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Window.Series
public import RH.Digits.Corrections.Window.API

/-!
# Factorization algorithm and template terms

This file defines:
* The two-sided correction `iterate` computing the two inverse factors at a speed threshold.
* Inverse factors `fast` and `slow` as series (the limits of this iteration).
* The window series at a speed interval and `insertWindow`, the expression for one extra
  slot, with that slot projected to fast blocks (important for peeling).
* Terms `Term` in the clock correction template, evaluated from the above.

We define the algorithm even for noncommuting letters (but the validity statements later
will only be for commuting letters).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

/-- Which range of speeds. -/
inductive Side
  | fast
  | slow

/-- Displacement `d` in the specified range, with degree `n`. -/
def Side.allows : Side → (u : ℝ) → (n : ℕ) → (d : ℝ) → Prop
  | .fast, u, n, d => n * u ≤ d
  | .slow, u, n, d => d < n * u

/-- Keep the blocks on one side of the speed threshold `u`, counting `n` extra slots
(used with `n` zero or one). -/
def cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : Ser →+ Ser where
  toFun f := ofCoeff fun s =>
    mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem coeff_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) (s : Multiset α) :
    coeff s (cut side t u n f) =
      mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f) :=
  rfl

variable (t : C → ℝ)

/-- One correction doubles the range of coefficients already determined. -/
def iterate (u : ℝ) (T : α → Mat) : ℕ → Ser × Ser
  | 0 => (1, 1)
  | n + 1 =>
    let v := iterate u T n
    let e := v.1 * expo T * v.2 - 1
    ((1 - cut .fast t u 0 e) * v.1, v.2 * (1 - cut .slow t u 0 e))

theorem coeff_iterate_empty (u : ℝ) (T : α → Mat) (n : ℕ) :
    coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, coeff_cut, ih]

/-- Inverse fast factor at speed threshold `u`. -/
def fast (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).1

/-- Inverse slow factor at speed threshold `u`. -/
def slow (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).2

/-- Window series at two thresholds `a,b`. -/
def window (a b : ℝ) (T : α → Mat) : Ser :=
  fast t a T * expo T * slow t b T

/-- Intermediate expression for the slot-insertion formula `insertWindow`,
with a constant matrix of degree one. -/
def mark (u : ℝ) (T : α → Mat) (L : Mat) : Ser :=
  cut .fast t u 1 (fast t u T * expo T * const L * slow t u T)

/-- Formula for inserting a slot into the window, using only blocks of that letter of
displacement `≥ a`. -/
def insertWindow (a b : ℝ) (T : α → Mat) (x : α) : Ser :=
  let L := mask (fun i j => a ≤ t i - t j) (T x)
  window t a b T * mark t b T L - mark t a T L * window t a b T

/-- A term in the correction template. It consists of:
* a window with the slots `slots` and one extra slot at a pad,
* followed (right multiplication) by a high factor with `high` bit slots,
* followed by an optional bit letter.
-/
@[ext]
structure Term (B : ℕ) where
  slots : Multiset (Letter B)
  pad : Fin B
  high : ℕ
  extra : Bool

variable {B : ℕ}

namespace Term

/-- Evaluate a term at the given letter matrices. -/
def eval (a b : ℝ) (T : Letter B → Mat) (e : Term B) : Mat :=
  coeff e.slots (insertWindow t a b T (.pad e.pad)) *
    coeff (Multiset.replicate e.high .bit) (fast t b T) *
    (if e.extra then T .bit else 1)

/-- Degree guarantees in the correction template.

The degree bound counts the extra bit factor unconditionally. The pad contributes `1`
to the scaled count but zero to the low count (`Letter.cost`). -/
structure Bounds (m k : ℕ) (e : Term B) : Prop where
  degree : e.slots.card + 1 + e.high + 1 ≤ 2 * k
  scaled : (e.slots.map Letter.scaled).sum + 1 = 2 * m * B
  cost : (e.slots.map Letter.cost).sum ≤ 2 * m * B - m

end Term

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
