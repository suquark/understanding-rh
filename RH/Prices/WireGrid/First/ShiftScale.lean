module
public import RH.Prices.WireGrid.First.ShiftMotion
public import RH.Prices.WireGrid.First.ShiftPrepare
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Give all old caps a common positive slack. Expanding the input sites
then pays a fixed overhead without expanding the target. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open WireTicket Flow

def dilate (b : ℕ) (Y : Obj K Plane) :=
  Obj.map (fun x => (b:ℝ) • x) Y

theorem contract (Y : Obj K Plane) (ny : Y ≠ 0) {t δ : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < δ) (o : Plane) :
    ∀ᶠ p in basic (allowedKit K), p (Obj.map (fun x => (1-t) • o + t • x) Y) ≤ t*p Y + δ := by
  let d := root Y
  filter_upwards [from_point d.lift (d.alive ny) d.X o ht hd] with p h
  have eq : Obj.map (fun i => (1-t) • o + t • d.X i) d.lift =
      Obj.map (fun x => (1-t) • o + t • x) Y := by
    have same := congrArg (Obj.map (fun x : Plane => (1-t) • o + t • x)) d.place
    rw [Obj.map_map] at same
    exact same
  rwa [eq,d.place] at h

theorem shrink (Y : Obj K Plane) (ny : Y ≠ 0) {b : ℕ} (hb : 0 < b)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in basic (allowedKit K), p Y ≤ (b:ℝ)⁻¹*p (dilate b Y) + δ := by
  have pos : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have ht : (b:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr pos).le,inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hb)⟩
  have live : dilate b Y ≠ 0 := (Obj.map_eq_zero ..).not.mpr ny
  filter_upwards [contract _ live ht hd 0] with p h
  have eq : ((fun x : Plane => (1-(b:ℝ)⁻¹) • (0:Plane) + (b:ℝ)⁻¹ • x) ∘
      (fun x : Plane => (b:ℝ) • x)) = id := by
    funext x
    simp [smul_smul,pos.ne']
  unfold dilate at h
  rwa [Obj.map_map,eq,Obj.map_id] at h

/-- A common offset can be included in a contraction centred away from zero. -/
theorem shifted_bound (Y : Obj K Plane) (ny : Y ≠ 0) {b s : ℝ}
    (hb : 0 ≤ b) (more : b < s) (y : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in basic (allowedKit K), p (Obj.map (fun x => s⁻¹ • (y + b • x)) Y) ≤
      b/s*p Y + δ := by
  have hs := hb.trans_lt more
  have ht : b/s ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hb hs.le,(div_le_one hs).mpr more.le⟩
  have factor : (1-b/s)*(s-b)⁻¹ = s⁻¹ := by
    have pos := sub_pos.mpr more
    field_simp
  have eq : (fun x : Plane => (1-b/s) • ((s-b)⁻¹ • y) + (b/s) • x) =
      (fun x : Plane => s⁻¹ • (y + b • x)) := by
    funext x
    rw [smul_smul,factor,smul_add,smul_smul,div_eq_mul_inv,mul_comm b]
  exact eq ▸ contract _ ny ht hd ((s-b)⁻¹ • y)

set_option maxHeartbeats 600000 in
theorem slack (Q : Finset (Obj K Plane × ℚ)) (live : ∀ z ∈ realFees Q, z.1 ≠ 0)
    (bad : ¬ Compatible (basic (allowedKit K)) (realFees Q)) :
    ∃ τ : ℚ, 0 < τ ∧ ∀ᶠ p in basic (allowedKit K),
      ¬ ∀ z ∈ Q, p z.1 ≤ (z.2:ℝ) + 2*τ := by
  let S := Q.biUnion fun z => z.1.finite_supp.toFinset
  obtain ⟨d,cov,b,η,hη,prev,deny⟩ := blocked _ live (not_frequently.mp bad) S
  obtain ⟨τ,hτ,half⟩ := exists_rat_btwn (show 0 < η/2 by positivity)
  refine ⟨τ,Rat.cast_pos.mp hτ,?_⟩
  by_cases ne : (basic (allowedKit K)).NeBot
  case neg => rw [not_neBot.mp ne]; simp
  let A := baseRows K
  have tests := b.passes prev (viewed A d.X)
  have exacts : ∀ᶠ p in basic (allowedKit K), ∀ i j, distTable p (d.X i) (d.X j) =
      dist (d.X i) (d.X j) := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => WireUpper.basic_edge (allowedKit K) (d.X i) (d.X j)
  filter_upwards [eventually_map.mp tests,exacts] with p checked exacts cap
  refine deny (pay (p ∘ Obj.map d.X)) checked ?_ ?_
  · intro i j
    simp only [edgeQuery,pay_single,Function.comp_apply,mapped,exacts,sub_self,abs_zero]
    exact hη.le
  intro y hy nz
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  have supp : z.1.supp ⊆ d.P := fun i hi => cov (mem_biUnion.mpr ⟨z,hz,by simpa using hi⟩)
  rw [pay_single]
  change p (Obj.map d.X (Obj.map d.index z.1)) ≤ (z.2:ℝ) + η
  rw [seat_keep d.order d.hub z.1 supp]
  linarith only [cap z hz,half]

end FiniteStock.Shifts
end
