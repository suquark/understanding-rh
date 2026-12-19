module
public import RH.Supplement.Certificates.SheetTensor
public import RH.Supplement.Certificates.Sheet.SheetInput
public import RH.Prices.Places.Joint.PayerRows

/-! Interpret all six arithmetic instructions in the same units as the
exact finite answer. Every implication starts with integer or rational
checks performed by the executable program. -/
@[expose] public section
section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Issue.Computation
variable {p : ℕ}

theorem matrix_iff (x y : RawCode) (c : Slice.Matrix x y) :
    (checked p (.matrix x y c)).isSome = true ↔
      live x.coeff = true ∧ live y.coeff = true ∧ (x.layout.prod y.layout).Pure c ∧
      (∀ a, small p (c a) = true) ∧ ∀ j, y.coeff j = ∑ i, x.coeff i * c (i,j) := by
  rw [← Slice.accepts,Slice.check,checked,make]
  split <;> simp [*]

end ExactPrice.Issue.Computation
end

open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound
namespace ExactPrice.Payments.Sparse

open Issue.Sheet

variable (p : ℕ) (h f : RawCode → ℝ)

def Law : Computation → Prop
  | .one => f gridOne = 0
  | .bounds x => ∃ i, maximum p x.coeff i = true ∧
      let s := digits p (x.coeff i) * Real.log p
      s ≤ f x ∧ f x ≤ h x + s
  | .product x y => f (gridProduct x y) = f x + f y
  | .scalar x z => f (write x (z • x.coeff)) = digits p z * Real.log p + f x
  | .matrix x y c => (x.layout.prod y.layout).Pure c ∧ (∀ a, small p (c a) = true) ∧
      (∀ j, y.coeff j = ∑ i, x.coeff i * c (i,j)) ∧ f y ≤ f x
  | .binary x z _ u => f (write x (x.coeff + z)) ≤ max (f x) (f (write x z)) + h (gridBit u)

theorem law {d : Computation} {r : PrimeRule}
    (e : Computation.checked p d = some r) (y : (r.read p).loss p h f ≤ 0) : Law p h f d := by
  have ok := Option.filter_eq_some_iff.mp e
  have a := ok.1
  cases d with
  | one =>
    cases a
    simpa only [PrimeRule.read,LocalTest.loss,sub_zero,abs_nonpos_iff,Law] using y
  | bounds x =>
    obtain ⟨i,v,rfl⟩ := Option.map_eq_some_iff.mp a
    refine ⟨i,List.find?_some v,?_,?_⟩
    · exact sub_nonpos.mp (max_le_iff.mp y).1
    · exact sub_nonpos.mp (max_le_iff.mp y).2
  | product x z =>
    cases a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp y)
  | scalar x z =>
    cases a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp y)
  | matrix x z c =>
    have xz := (Computation.matrix_iff x z c (p:=p)).mp (by rw [e]; rfl)
    rw [Computation.make,ite_eq_left (Slice.recovered x z c xz.2.2.1)] at a
    cases a
    exact ⟨xz.2.2.1,xz.2.2.2.1,xz.2.2.2.2,sub_nonpos.mp y⟩
  | binary x z m u =>
    cases a
    exact sub_nonpos.mp y

theorem command {j : RationalRead.Job} {q : RationalRead.Query j} {d : Sheet.Action}
    (ok : Sheet.submit j d = some q) :
    q.v.val.val = d.1 ∧ Computation.checked d.1 d.2 = some q.rule := by
  unfold Sheet.submit at ok
  split at ok
  · dsimp only at ok
    split at ok
    · split at ok
      · rename_i v
        cases ok
        exact ⟨rfl,(Option.some_get v).symm⟩
      · contradiction
    · contradiction
  · contradiction

end ExactPrice.Payments.Sparse
end
