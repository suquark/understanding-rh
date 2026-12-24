module
public import RH.Prices.WireGrid.Order.FlowScale
public import RH.Prices.WireGrid.Transfer.OneCharge

/-! Use the retained columns as ordinary inputs. The only output
with a payment certificate is the tensor whose cap is decreased. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open FiniteStock WireTicket Finset
open scoped Classical
namespace FiniteStock.Flow
variable {K : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
  {L : Finset (Obj K Plane × ℚ)} {r u : ℚ} {T : Obj K Plane}

set_option maxHeartbeats 800000 in
theorem single_cap (hr : 0 < r) (hu : 1 ≤ u) (nz : T ≠ 0)
    (live : ∀ y ∈ realFees L, y.1 ≠ 0) (ticket : Sale L r T u)
    (bad : ¬ Compatible (basic (allowedKit K)) (insert (T,(u:ℝ)) (realFees L))) :
    ∀ᶠ p in basic (allowedKit K), ¬ Holds (realFees L) p := by
  by_cases nn : ∀ q ∈ L, 0 ≤ q.2
  case neg =>
    filter_upwards [positive (allowedKit K)] with p pos ok
    exact nn fun q hq => Rat.cast_nonneg.mp ((pos q.1).trans (ok _ (realFees_mem.mpr hq)))
  obtain ⟨D,supp,n,I,inst,t,f,z,price,_,_,fees,enlarged,placed,old⟩ :=
    Shifts.offer hr hu nz live ticket bad nn
  let _ : Nonempty I := ⟨t.table.left (D.index 0,D.index 0)⟩
  have placed' : Shifts.Placed D.X (t.r+1) t.table f z := by rwa [price]
  obtain ⟨A,q,d,V,hq,hd,strict,room,stock,no⟩ := Shifts.Second.produce t enlarged placed'
  filter_upwards [no (issue t A q d V hq hd strict room stock old)] with p reject ok
  apply reject
  rw [fees]
  intro q hq
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  change p (Obj.map D.X (Obj.map D.index a.1)) ≤ (a.2:ℝ)
  rw [seat_keep D.order D.hub a.1 (supp a ha)]
  exact ok _ (realFees_mem.mpr ha)

theorem single : WireCharge.Single (allowedKit K) := by
  intro Q T r u hr hu nz live bill E caps high
  let old := E.image fun z => (z.1,(⌊z.2⌋₊:ℚ))
  have same : realFees (Q ∪ old) = realFees Q ∪ E := by
    rw [realFees,image_union]
    congr 1
    rw [show old = _ from rfl,image_image]
    conv_rhs => rw [←Finset.image_id (s:=E)]
    apply image_congr
    intro z hz
    obtain ⟨m,hm⟩ := (caps z hz).2
    exact Prod.ext rfl (by simp [hm])
  have alive : ∀ y ∈ realFees (Q ∪ old), y.1 ≠ 0 := by
    rw [same]
    exact fun y hy => (mem_union.mp hy).elim (live y) (fun h => (caps y h).1)
  have bad : ¬ Compatible (basic (allowedKit K)) (insert (T,(u:ℝ)) (realFees (Q ∪ old))) := by
    rw [same]
    intro h
    apply high
    refine h.mono fun p holds z hz => holds _ ?_
    rcases mem_insert.mp hz with rfl|old
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_union_right _ old)
  have no := single_cap hr hu nz alive (bill.mono subset_union_left) bad
  rw [same] at no
  filter_upwards [no] with p reject retained paid
  apply reject
  intro z hz
  exact (mem_union.mp hz).elim
    (fun h => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2)).trans (paid z h))
    (retained z)

end FiniteStock.Flow
end
