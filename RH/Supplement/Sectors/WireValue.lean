module
public import RH.Supplement.Sectors.WireCourse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded precision for the k-dimensional channel of any finite positive size. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.IssuedLevel
open Certified.RationalRead.LocalBound.FiniteDemand

open Channel

namespace Signal

variable (jobs : List RationalRead.Job) (A : List Ask) (m : ℕ) (g : GroundInput)

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {y : Readings K}
    (ok : fits w (askAll jobs A m g) y)
    (j : RationalRead.Job) (hj : j ∈ jobs) (p : ↥j.primes)
    (a : Ask) (ha : a ∈ A)

include ok hj ha in
theorem quote :
    |(charge j p (y ∘ Issue.decode w) a).val -
      dist (Survey.site a.sites.1) (Survey.site a.sites.2) * Real.log a.k| ≤ 1/((m:ℝ)+1) := by
  let u := (response y).P _ (j.lift w p)
  have b := bracket a.sites p a.pos (a.n m) w u
    (tested A m _ _ j (paid jobs A m g w ok j hj) p a ha)
  have line := ternary jobs A m g w ok j hj p a ha
  have hn : 0 < (a.n m:ℝ) := by unfold Ask.n; positivity
  have prec : 2*((a.b m:ℝ)+1) ≤ (Channel.level A m:ℝ)+1 :=
    (show 2*((a.b m:ℝ)+1) ≤ (Channel.level A m:ℝ) from by
      exact_mod_cast Channel.high A m a ha).trans (le_add_of_nonneg_right zero_le_one)
  have id : (a.n m:ℝ) = (2*(ceiling a.sites:ℝ)+1)*((m:ℝ)+1) := by
    unfold Ask.n
    push_cast
    rfl
  exact Channel.arithmetic dist_nonneg (distance a.sites) (Nat.cast_nonneg _) hn
    (Nat.cast_nonneg _) prec (by positivity) id (logarithms a.pos (a.n m)) b line

end Signal
end ExactPrice.Payments.IssuedLevel
end
