module
public import RH.Supplement.Residues.Extension.LiftCases

/-! Renaming the entries of an integer tensor and reducing commute.
This is needed for queries that do not occur literally in the original list. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent.Named RationalRead

variable {p : ℕ} [Fact p.Prime]

theorem nz_lift {c : RawCode} (h : modEntries p c ≠ 0) : ¬ c.zero := by
  intro hz
  apply h
  funext i
  simp [modEntries,hz i]

/-- A nonzero reduction already guarantees that the integral table
is nonzero. This applies to any choice of integer representatives. -/
def ofIntegral {c : RawCode} (live : modEntries p c ≠ 0)
    (int : ∀ i, c.coeff i = (c.coeff i).num) : Lift p :=
  ⟨c,by
    rw [integerTarget,Bool.and_eq_true]
    refine ⟨(live_iff (RingEquiv.refl ℚ) _).mpr ?_,decide_eq_true int⟩
    exact fun h => nz_lift live (fun x => congrFun h x),live⟩

theorem rename (a : Lift p) (c : RawCode) (e : a.code.equal c = true) :
    ∃ b : Lift p, b.code = c ∧ a.name = b.name := by
  have iso : a.code.isomorphic c := ((of_decide_eq_true e :
    (a.code.zero ∧ c.zero) ∨ a.code.isomorphic c)).resolve_left
        (fun k => nz_lift a.live k.1)
  obtain ⟨f,hf,inj,onto⟩ := iso
  have coeff (x) : modEntries p a.code x = modEntries p c (f x) := by
    simp only [modEntries,hf.1 x]
  have live : modEntries p c ≠ 0 := by
    intro h
    apply a.live
    funext x
    exact (coeff x).trans (congrFun h _)
  let b := ofIntegral live (by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    rw [← hf.1]
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp a.integral).2 x)
  refine ⟨b,rfl,?_⟩
  apply (Lift.iso_of_residue a b).mp
  refine ⟨f,⟨?_,hf.2⟩,inj,onto⟩
  intro i
  exact congrArg (fun r : ZMod p => (r.val : ℚ)) (coeff i)

end ExactPrice.Residue.Room
end
