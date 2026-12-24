module
public import RH.Prices.WireGrid.First.ShiftScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Keep the target unchanged. Enlarge only the input coordinates, with a
fixed small increase in price per unit of scale. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open WireTicket

def expand (b : ℕ) (x : Plane) : Plane := (b:ℝ) • x

lemma bundle_live {T : Obj K ι} {Q : Finset (Obj K ι × ℚ)} (nz : T ≠ 0)
    (live : ∀ z ∈ realFees Q, z.1 ≠ 0) (a : ι → ι) (b : ℕ) (τ u : ℚ) :
    ∀ z ∈ realFees (bundle T u Q a b τ), z.1 ≠ 0 := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  rcases mem_insert.mp hy with rfl|other
  · exact nz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp other
  exact (Obj.map_eq_zero ..).not.mpr (live _ (realFees_mem.mpr hw))

lemma bundle_floor {T : Obj K ι} {Q : Finset (Obj K ι × ℚ)} (a : ι → ι)
    {b : ℕ} {τ u μ : ℚ} (nn : ∀ z ∈ Q, 0 ≤ z.2)
    (hb : 0 < b) (ht : 0 < τ) (hu : μ ≤ u) (hτ : μ ≤ τ) :
    ∀ z ∈ bundle T u Q a b τ, μ ≤ z.2 := by
  intro z hz
  rcases mem_insert.mp hz with rfl|other
  · exact hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp other
  have h := nn w hw
  exact hτ.trans ((le_add_of_nonneg_left h).trans
    (le_mul_of_one_le_left (add_nonneg h ht.le) (Nat.one_le_cast.mpr hb)))

theorem enlarge {T : Obj K Plane} {Q : Finset (Obj K Plane × ℚ)} {u : ℚ}
    (nz : T ≠ 0) (live : ∀ z ∈ realFees Q, z.1 ≠ 0)
    (bad : ¬ Compatible (basic (allowedKit K)) (insert (T,(u:ℝ)) (realFees Q))) :
    ∃ τ : ℚ, 0 < τ ∧ ∀ b : ℕ, 0 < b →
      ¬ Compatible (basic (allowedKit K)) (realFees (bundle T u Q (expand b) b τ)) := by
  have eq : realFees (insert (T,u) Q) = insert (T,(u:ℝ)) (realFees Q) := by
    rw [realFees,image_insert]; rfl
  have living : ∀ z ∈ realFees (insert (T,u) Q), z.1 ≠ 0 := by
    rw [eq]
    intro y hy
    rcases mem_insert.mp hy with rfl|other
    · exact nz
    exact live y other
  obtain ⟨τ,hτ,deny⟩ := slack _ living (by rwa [eq])
  refine ⟨τ,hτ,?_⟩
  intro b hb
  have ht : 0 < (τ:ℝ) := Rat.cast_pos.mpr hτ
  have pos : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have all := (eventually_all_finset Q).mpr fun z hz =>
    shrink z.1 (live _ (realFees_mem.mpr hz)) hb ht
  apply not_frequently.mpr
  filter_upwards [deny,all] with p no small paid
  apply no
  intro y hy
  rcases mem_insert.mp hy with rfl|other
  · exact (paid _ (realFees_mem.mpr (mem_insert_self ..))).trans
      (le_add_of_nonneg_right (by positivity))
  have inc : (dilate b y.1,(b:ℚ)*(y.2+τ)) ∈ bundle T u Q (expand b) b τ :=
    mem_insert_of_mem (mem_image_of_mem (fun z => (Obj.map (expand b) z.1,(b:ℚ)*(z.2+τ))) other)
  have q := paid _ (realFees_mem.mpr inc)
  change p (dilate b y.1) ≤ (((b:ℚ)*(y.2+τ):ℚ):ℝ) at q
  push_cast at q
  refine (small y other).trans ((add_le_add
    (mul_le_mul_of_nonneg_left q (inv_pos.mpr pos).le) le_rfl).trans_eq ?_)
  rw [inv_mul_cancel_left₀ pos.ne']
  ring

/-- The same list, viewed on the finite sites of the old test. -/
theorem reindex (d : Sites (1 : Obj K Plane)) (T : Obj K Plane)
    (Q : Finset (Obj K Plane × ℚ)) (u τ : ℚ) (b : ℕ)
    (cover : ∀ z ∈ Q, z.1.supp ⊆ d.P) :
    shifted d.index (bundle T u Q (expand b) b τ) =
    bundle (Obj.map d.index T) u (shifted d.index Q) (d.index ∘ expand b ∘ d.X) b τ := by
  unfold bundle shifted
  rw [image_insert,image_image,image_image]
  congr 1
  apply image_congr
  intro z hz
  simp only [Function.comp_apply]
  have place : Obj.map d.X (Obj.map d.index z.1) = z.1 :=
    seat_keep d.order d.hub z.1 (cover z hz)
  rw [←Obj.map_map,←Obj.map_map,place]

end FiniteStock.Shifts
end
