-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Upper.BillAction
public import RH.Certificates.Tables.EntryIndex
import RH.Tensor.Scalars.Value

/-! Pointwise divisibility tests for a single prime in a finite request.
    No global hot price is assumed. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical

namespace Certified.RationalRead.LocalBound.FiniteDemand.SmallTests
variable {K : Subfield ℂ} [NumberField K] {X : Type} [Finite X]
  (Z : Kit K) {d : Unified.Task K} (v : ↥d.primes)

variable {L : Layout Plane X} {s : Finset Plane} (rat : RationalSites s)
  (sub : L.supp ⊆ s) {T : X → K}
include rat sub

theorem selected (i : X) (nz : T i ≠ 0)
    (top : ∀ x, v.val.abv (T x) ≤ v.val.abv (T i)) :
    ∀ᶠ u in demand Z, log (v.val.abv (T i)) ≤ u.P d v (ticket L T) ∧
      u.P d v (ticket L T) ≤ d.hat u.H (ticket L T) + log (v.val.abv (T i)) := by
  have cert : AtPrime s v.val (.bounds (ticket L T) (WithZero.log (v.val.reading (T i)))) :=
    .bounds L T sub i nz (fun x => (v.val.abv_le_iff ..).mp (top x)) _ rfl
  have fixed : hits (K:=K) (.bounds (ticket L T) (WithZero.log (v.val.reading (T i)))) := by
    rw [hits,LocalTest.map,show Obj.map snap (ticket L T) = _ from on_grid rat sub T]
  filter_upwards [hot Z d v ⟨s,rat,cert⟩ fixed] with u a
  rw [v.val.abv_eq_step nz,log_zpow]
  exact ⟨sub_nonpos.mp (max_le_iff.mp a).1,sub_nonpos.mp (max_le_iff.mp a).2⟩

/-- Any listing of the coefficients gives the same valid bound.
Only the listing and the rational prime enter the scan. -/
theorem listed {n : ℕ} (w : ℚ ≃+* K) (e : Fin n ≃ X) (c : Fin n → ℚ)
    (ht : ∀ i, w (c i) = T (e i)) (nz : live c = true) {C : ℝ}
    (limit : ∀ x, T x ≠ 0 → log (v.val.abv (T x)) ≤ C) :
    ∀ᶠ u in demand Z, u.P d v (ticket L T) ≤ d.hat u.H (ticket L T) + C := by
  let i := Entry.chosen v.val.resPrime.val c nz
  obtain ⟨good,top⟩ := (maximum_iff w v.val c i).mp (Entry.valid _ _ nz)
  rw [ht] at good
  have hi (x : X) : v.val.abv (T x) ≤ v.val.abv (T (e i)) := by
    obtain ⟨j,rfl⟩ := e.surjective x
    rw [← ht j,← ht i]
    exact (v.val.abv_le_iff ..).mpr (top j)
  filter_upwards [selected Z v rat sub (e i) good hi] with u a
  exact a.2.trans (add_le_add le_rfl (limit _ good))

theorem upper (nz : T ≠ 0) {C : ℝ}
    (limit : ∀ x, T x ≠ 0 → log (v.val.abv (T x)) ≤ C) :
    ∀ᶠ u in demand Z, u.P d v (ticket L T) ≤ d.hat u.H (ticket L T) + C := by
  let w := v.val.decode.symm
  obtain ⟨_,⟨labels⟩⟩ := Finite.exists_equiv_fin X
  let e := labels.symm
  let c := v.val.decode ∘ T ∘ e
  have h (i) : w (c i) = T (e i) := v.val.decode.symm_apply_apply _
  refine listed Z v rat sub w e c h ((live_iff w c).mpr ?_) limit
  intro bad
  apply nz
  funext x
  obtain ⟨i,rfl⟩ := e.surjective x
  rw [← h]
  exact congrFun bad i

end Certified.RationalRead.LocalBound.FiniteDemand.SmallTests
end
