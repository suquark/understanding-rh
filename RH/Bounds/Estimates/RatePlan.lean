module
public import RH.Bounds.Estimates.RateNumber
public import RH.Bounds.PrimePowers.Schedule.SectorBends
public import RH.Coefficients.Masks.Affine
public import RH.Bounds.PrimePowers.Readout.Tent
public import RH.Digits.Comparison.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A straight tent contributes one hinge. With the extra row
there can be a second hinge. Only two rational comparisons decide. -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
open ExactPrice.Offset
namespace ExactPrice.Temperatures

abbrev Term := ℚ × ℚ

/-- (q,c) stands for the positive part of qx - cB. -/
def plan (p d : ℚ) (extra : Bool) : List Term :=
  if extra then
    if d < 0 then [(p,2),(d,1)]
    else if 2*d ≤ p then [(p,2)] else [(d,1),(p-d,1)]
  else [(p,2)]

theorem valid (p d : ℚ) (extra : Bool) : ∀ e ∈ plan p d extra, 0 < e.2 := by
  unfold plan
  split_ifs <;> simp

noncomputable section
def pair (B : ℝ) (e : Term) : Pair := Line.pair ⟨e.1,-((e.2:ℝ)*B)⟩

theorem singleton (B : ℝ) (p c : ℚ) (P : Plane) (l : List Term) :
    hinges (((p,c)::l).map (pair B)) P =
      max ((p:ℝ)*P 0 - (c:ℝ)*B) 0 + hinges (l.map (pair B)) P := by
  rw [List.map_cons,hinges_cons,PL.add_apply]
  congr 1
  change max (pair B (p,c) P) 0 = _
  rw [pair,Line.pair_apply]
  simp [Line.eval,sub_eq_add_neg]

theorem separate {p d B : ℝ} (hp : 0 < p) (hd : d < 0) (hb : 0 < B) (x : ℝ) :
    max (max (p*x-2*B) 0) (d*x-B) = max (p*x-2*B) 0 + max (d*x-B) 0 := by
  rcases le_total 0 x with h|h
  · have u : d*x-B ≤ 0 := (sub_nonpos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg hd.le h).trans hb.le))
    rw [max_eq_right u,add_zero,max_eq_left (u.trans (le_max_right _ _))]
  have u : p*x-2*B ≤ 0 := by linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le h,hb]
  rw [max_eq_right u,zero_add,max_comm]

theorem redundant {p d B : ℝ} (hd : 0 ≤ d) (h : 2*d ≤ p) (hb : 0 < B) (x : ℝ) :
    max (max (p*x-2*B) 0) (d*x-B) = max (p*x-2*B) 0 := by
  apply max_eq_left
  rcases le_total 0 x with hx|hx
  · have g := mul_le_mul_of_nonneg_right h hx
    linarith only [g,le_max_left (p*x-2*B) 0,le_max_right (p*x-2*B) 0]
  exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hd hx).trans hb.le)).trans
    (le_max_right _ _)

theorem adjacent {p d B : ℝ} (hp : d < p) (hd : p < 2*d) (hb : 0 < B) (x : ℝ) :
    max (max (p*x-2*B) 0) (d*x-B) = max (d*x-B) 0 + max ((p-d)*x-B) 0 := by
  have u : (p-d)*x-B ≤ max (d*x-B) 0 := by
    rcases le_total 0 x with hx|hx
    · have g := mul_le_mul_of_nonneg_right (show p-d ≤ d by linarith only [hd]) hx
      exact (show (p-d)*x-B ≤ d*x-B by linarith only [g]).trans (le_max_left _ _)
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp).le hx).trans hb.le)).trans
      (le_max_right _ _)
  rw [add_max,max_add,add_zero,zero_add,
    show d*x-B+((p-d)*x-B) = p*x-2*B by ring,max_assoc,
    max_assoc,max_eq_right u,max_comm (d*x-B) 0]

end
end ExactPrice.Temperatures
end
