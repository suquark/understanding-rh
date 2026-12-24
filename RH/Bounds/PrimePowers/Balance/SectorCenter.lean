-- Modified for the binary proof. See NOTICE.
module
public import RH.Bounds.PrimePowers.Sector.SectorLow
public import RH.Geometry.Sharing.Lanes.PaperJoint
public import RH.Bounds.Reading.CoverSector
import RH.Prices.Views.Restrictions
import RH.Coefficients.Bose.Basic
import RH.Coefficients.Sectors.Presentation

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Unified.Observation Activation Graded
variable (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

section
variable {X I : Type} [Finite X] [Finite I] [Subsingleton (Deg X I)]

omit [NumberField K] in
theorem collapsed (A : Graded K L X I) (n : ℕ) (d : Deg X I) :
    ((Certified.Watch.seen A.label.center (fun l => A.coeff l 0)) ^ n).Res
      (Certified.Watch.seen (A.sectorView n d) (A.sector n d)) := by
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0, Subsingleton.elim ..⟩⟩, fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  let C := A.label.center
  let b := fun l => A.coeff l 0
  have prod : (C.layout.pow n).IRes ⊤ (tpow (C.expand b) n)
      (C.pow n).layout ((C.pow n).expand (tpow b n)) := by
    have f : C.pow n ≤ (C.layout.pow n).view.comap (fun x j => C.encode (x j)) :=
      fun _ _ _ h j => (C.rel_layout_encode ..).mp (h j)
    have k := View.ires_to_expand (⊤ : Subring K) (tpow b n) _
      (fun x j => C.encode (x j)) f
    unfold tpow at k ⊢
    rw [View.push_tpi] at k
    exact k
  have res : (C.pow n).Res (tpow b n) (A.sectorView n d) (A.sector n d) := by
    refine View.ires_equiv (R:=⊤) (Equiv.prodUnique _ _).symm ?_ ?_
    · intro s x y h
      refine ⟨h,fun j => ?_⟩
      exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    intro x
    exact Finset.prod_congr rfl fun j _ => congrArg _ (Subsingleton.elim ..)
  rw [Certified.Watch.seen,Certified.Watch.seen,← Raw.power_obj]
  exact Obj.res_obj.mpr (Layout.IRes.res (Layout.IRes.trans prod res))

end

open Sensors
attribute [local implicit_reducible] Sensors.empty Bose.empty Bose.masks Bose.addRows Bose.addTaps

lemma no_sensors [Nonempty L] (t : ℝ) :
    Costs (plus Z) (point i V Sensors.empty t)
      (fun (_:Unit) u => u.H (centerRaw K V).obj) 0 := by
  let A := pricedSectors i V Sensors.empty t
  let S := (Sensors.empty : Sensors (𝓞 ℚ) L)
  have : IsEmpty S.I := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Sensors.slot S) := by unfold Sensors.slot; infer_instance
  have : IsEmpty (S.bose V).I := by
    unfold bose View.maskBose Bose.masks Bose.addTaps Bose.addRows Bose.empty
    infer_instance
  have subs : Subsingleton (Deg (Sensors.slot S) ((S.bose V).map (Thermal.Witness.ints i)).I) :=
    inferInstanceAs (Subsingleton (Deg (Sensors.slot S) (S.bose V).I))
  have one : (fun l => A.coeff l 0) = 1 := by
    funext l
    simp [A,Bose.graded,Bose.powers]
  have clear : S.dummy t = 0 := by unfold dummy; exact Fintype.sum_empty _
  have nz : (centerRaw K V).obj ≠ 0 := Raw.obj_ne.mpr
    ((V.separates_center.expand_eq_zero _).not.mpr one_ne_zero)
  refine Costs.of_le fun r => ⟨(),?_⟩
  have h := collapsed A r.val.1 r.val.2
  rw [one] at h
  change ((centerRaw K V).obj ^ r.val.1).Res _ at h
  filter_upwards [qres Z h,qpow Z nz r.val.1] with u hi eq
  have score : A.score r.val.2 = 0 := (congrArg A.score
    (Subsingleton.elim _ 0)).trans (map_zero A.score)
  have hn : 0 < (r.val.1 : ℝ) := by exact_mod_cast r.prop.1
  rw [eq,mul_comm] at hi
  change A.evaluation r u.H - S.dummy t ≤ u.H (centerRaw K V).obj + 0
  rw [clear,sub_zero,add_zero,Graded.evaluation,score,add_zero,div_le_iff₀ hn]
  exact hi

end Certified.RationalRead.LocalBound.FiniteDemand
end
