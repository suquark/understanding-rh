module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.Demand.DemandReveal
public import RH.Geometry.Width.Width
public import RH.Digits.Labels.Cell

/-! Revealing local data on additional legs charges only the difference
    of the widths. All the old vertices have been accounted for. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Table G)
include rows

variable {E X : Type} [Finite E] [Finite X]

theorem reveal_cell [Nonempty E] (V : View Plane E) (x : E → X)
    (U : Cell) (t : Finset Plane) (hx : V.center.HoldsOn U x)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, valueAt p (V ⊔ View.copies t x) ≤
      valueAt p V + ((U ⊔ Cell.hull t).width - U.width) * log (Nat.card X) + δ := by
  have : Nonempty X := ⟨x Classical.ofNonempty⟩
  let s := insert 0 U.vertices
  have ha : V.center.HoldsOn (s : Finset Plane) x := by
    refine hx.subset ?_
    rw [show s = insert 0 U.vertices from rfl,Finset.coe_insert]
    exact Set.insert_subset U.zero_mem U.vertices_subset
  have hu : Cell.hull (U.vertices ∪ t) = U ⊔ Cell.hull t := by
    rw [Cell.hull_eq_sup,Finset.sup_union,← Cell.hull_eq_sup,Cell.hull_vertices,
      ← Cell.hull_eq_sup]
  have live : (V.center ⊔ View.copies s x).expand (1:E → K) ≠ 0 := by
    rw [← View.center_sup_left]
    exact ((V ⊔ View.copies s x).separates_center.expand_eq_zero _).not.mpr one_ne_zero
  have e := exposure rows (V.center ⊔ View.copies s x) 1 x s t (Finset.insert_nonempty ..)
    (fun _ h => (View.has_copies h x).mono le_sup_right) live (half_pos pos)
  unfold s at e
  rw [Finset.insert_union,← Cell.width_hull,hu,← Cell.width_hull,Cell.hull_vertices] at e
  have forget : V.center ⊔ View.copies t x ≤ (V.center ⊔ View.copies s x) ⊔ View.copies t x :=
    sup_le_sup_right le_sup_left _
  unfold valueAt
  rw [View.center_sup_left]
  filter_upwards [seat_mono rows.toReading forget,holdings rows.toReading V.center x s ha (half_pos pos),e] with p a b c
  unfold seat at *
  linarith only [a,b,c]

end Certified.Watch.Direct
end
