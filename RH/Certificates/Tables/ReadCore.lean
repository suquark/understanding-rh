module
public import RH.Certificates.Elimination.NumberKeys
public import RH.Certificates.Tables.PageCover
public import RH.Certificates.Unified.LogPages
public import RH.Certificates.Commands.CodeCover
public import RH.Certificates.Elimination.LogNames
public import RH.Certificates.Unified.UnifiedForms
public import Mathlib.Data.Finset.Sort

/-! A common global key for each grid tensor. The prime order is used
only to read one proof tree per place of a job. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget
namespace Certified.RationalRead
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

namespace Name
omit [NumberField K] in
lemma cell_iff (a b : RawCode) : a.equal b = true ↔
    Watch.place (a.obj w) = Watch.place (b.obj w) := by
  rw [RawCode.equal_iff _ _ w]
  refine ⟨fun h => congrArg _ h,fun h => ?_⟩
  simpa only [as_named] using congrArg (Obj.map index) h

end Name

local instance primeOrd : LinearOrder Nat.Primes :=
  LinearOrder.lift' Subtype.val Subtype.val_injective

def Job.order (j : Job) := j.primes.attach.sort (· ≤ ·)

noncomputable section
open scoped Classical

def Job.lift (j : Job) : ↥j.primes ≃ ↥(j.task w).primes where
  toFun p := ⟨placeOf w p.val,(j.mem w).mpr p.property⟩
  invFun v := ⟨v.val.resPrime,(j.mem w).mp (by rw [placeOf_res];exact v.property)⟩
  left_inv _ := rfl
  right_inv v := Subtype.ext (placeOf_res w v.val)

theorem order_sum (j : Job) (f : ↥(j.task w).primes → ℝ) :
    (j.order.map (fun p => f (j.lift w p))).sum = ∑ v, f v := by
  rw [Job.order,((Finset.sort_perm_toList _ _).map _).sum_eq, Finset.sum_map_toList]
  exact Equiv.sum_comp (j.lift w) f

abbrev seen (c : RawCode) := Watch.place (c.obj w)

end
end Certified.RationalRead
end
