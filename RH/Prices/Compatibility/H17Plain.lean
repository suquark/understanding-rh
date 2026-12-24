-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Compatibility.H17Cube

/-! Transport an entry bound back to the prescribed layout. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)
    {δ : ℝ} (v : d.s) {X : Type} [Finite X] {B : Finset Plane}

namespace Desk

theorem entry {i : Obj K Plane} {k : ℤ} (sub : B ⊆ d.S)
    (legal : AtPrime B v.val (.bounds i k)) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, (LocalTest.bounds i k).loss v.val.resPrime.val a.H (a.P v) ≤ δ := by
  cases legal with
  | @bounds Y inst L T bd x nz top k eq =>
    let := Fintype.ofFinite Y
    have non : T ≠ 0 := fun z => nz (congrFun z x)
    have maxeq : Finset.univ.sup (fun j => v.val.reading (T j)) = v.val.reading (T x) :=
      le_antisymm (Finset.sup_le fun j _ => top j)
        (Finset.le_sup (f:=fun j => v.val.reading (T j)) (Finset.mem_univ x))
    filter_upwards [d.get Z v (ticket L T) (Raw.obj_ne.mpr non) hd] with a h
    rw [amount,d.top_order,maxeq,eq,d.fixed_ticket L (Set.Subset.trans bd sub)] at h
    exact max_le (by linarith only [h.1]) (by linarith only [h.2])

end Desk
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
