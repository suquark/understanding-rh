module
public import RH.Bounds.Upper.BillRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
namespace Certified.RationalRead.LocalBound
variable {K : Subfield ℂ} (w : ℚ ≃+* K)

open scoped Classical
variable [NumberField K]
namespace FiniteDemand
variable (Z : Kit K) (d : Unified.Task K) (v : ↥d.primes)

lemma zero : ∀ᶠ u in demand Z, u.P d v 1 = 0 := by
  have r : CertifiedOn (K:=K) v.val (.one 1) := ⟨∅,by simp [RationalSites],.one⟩
  simpa only [LocalTest.loss,abs_nonpos_iff,sub_zero] using
    hot Z d v r (by simp [hits,LocalTest.map])

lemma product (x y : Ceiling.Entry K) :
    ∀ᶠ u in demand Z, u.P d v (x*y).val = u.P d v x.val + u.P d v y.val := by
  have p := hot Z d v (mul_cert v.val x y) (by
    simp only [hits,LocalTest.map,show Obj.map snap x.val = _ from shown x,
      show Obj.map snap y.val = _ from shown y, show Obj.map snap (x*y).val = _ from shown (x*y)])
  simpa only [LocalTest.loss,abs_nonpos_iff,sub_eq_zero] using p

lemma power (x : Ceiling.Entry K) (n : ℕ) :
    ∀ᶠ u in demand Z, u.P d v (x^n).val = (n:ℝ) * u.P d v x.val := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa only [Nat.cast_zero,zero_mul,show (1 : Ceiling.Entry K).val = 1 from rfl] using zero Z d v
  | succ n ih =>
    filter_upwards [ih,product Z d v (x^n) x] with u r p
    rw [pow_succ,p,r,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

end FiniteDemand

end Certified.RationalRead.LocalBound
end
