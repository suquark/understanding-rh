module
public import RH.Bounds.Assembly.DemandPressure
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

lemma qres {x y : Obj K Plane} (h : x.Res y) :
    ∀ᶠ u in plus Z, u.H y ≤ u.H x := by
  filter_upwards [(issued Z).eventually (trial_res Z h)] with u e
  exact mul_le_mul_of_nonneg_right e (log_nonneg (by norm_num : (1:ℝ) ≤ 2))

lemma qmul {x y : Obj K Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ u in plus Z, u.H (x*y) = u.H x + u.H y := by
  filter_upwards [(issued Z).eventually (trial_mul Z hx hy)] with u e
  change u.h (x*y) = u.h x + u.h y at e
  simp only [Unified.Row.H,e,add_mul]

lemma qpow {x : Obj K Plane} (hx : x ≠ 0) (n : ℕ) :
    ∀ᶠ u in plus Z, u.H (x^n) = (n:ℝ)*u.H x := by
  induction n with
  | zero =>
    filter_upwards [qmul Z (x:=1) (y:=1) one_ne_zero one_ne_zero] with u e
    simp only [one_mul] at e
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    linarith only [e]
  | succ n ih =>
    filter_upwards [ih,qmul Z (pow_ne_zero n hx) hx] with u e h
    rw [pow_succ,h,e,Nat.cast_succ,add_mul,one_mul]
end Certified.RationalRead.LocalBound.FiniteDemand
end
