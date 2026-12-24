-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Balance.SectorBill
public import RH.Bounds.PrimePowers.Schedule.SectorFees

/-! Add unshifted sensors to the local comparison while retaining the
original sector. Their reference payments cancel individually. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampTags
open Thermal.Witness Activation Graded Gain Primes Bose.Paper Panel Window
variable {L R : Type} [CommRing R] {Ω : Type*} {G : Filter Ω}

theorem enter (F : Readout G R L) (V : View Plane L) (S U : Sensors R L)
    {t : ℝ} (lo : Lower F t) (free : Free F t)
    (kept : ∀ j, U.Has (S.z j) (S.tent j)) {A : Panel G}
    (start : A + value G (S.dummy t) ≤ F.run (S.bose V)) :
    A + value G (U.dummy t) ≤ F.run (U.bose V) := by
  let T := Bose.empty R V
  let x (i : S.I) : Signal R L Empty := Signal.C (S.z i)
  let y (j : U.I) : Signal R L Empty := Signal.C (U.z j)
  have dom : measured F T S.masks x t ≤ measured F T U.masks y t := by
    apply family_dom F T S.masks x U.masks y lo free
    intro i
    have zero : (U.bose V).Read (Signal.C (S.z i)) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    unfold x
    rw [Signal.rename_C]
    refine ⟨(S.masks i).profile ⊔ 0,?_,(S.neg i).trans_le (le_max_right ..),le_sup_left⟩
    exact (Sensors.Has.read V (kept i)).sup zero
  have bound : F.run (S.bose V) + value G (-S.dummy t) ≤
      F.run (U.bose V) + value G (-U.dummy t) := by
    simpa only [measured,bill,finsum_eq_sum_of_fintype,Sensors.dummy] using dom
  have norm := (add_le_add_left start _).trans bound
  rw [add_assoc,←value_add,add_neg_cancel,value_zero,add_zero] at norm
  have top := add_le_add_left norm (value G (U.dummy t))
  rwa [add_assoc,←value_add,neg_add_cancel,value_zero,add_zero] at top

end RampTags
end
