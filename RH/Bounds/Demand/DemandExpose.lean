module
public import RH.Bounds.Demand.DemandReveal
public import RH.Geometry.Width.Width
public import RH.Digits.Labels.Cell

/-! Revealing local data on additional legs charges only the difference
    of the widths. All the old vertices have been accounted for. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Table G)
include rows

variable {E X : Type} [Finite E] [Finite X]

lemma exposure [Nonempty X] (V : View Plane E) (T : E → K) (x : E → X)
    (s t : Finset Plane) (hs : s.Nonempty) (hx : ∀ i ∈ s, V.Has i x)
    (nz : V.expand T ≠ 0) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, p (seen (V ⊔ View.copies t x) T) * log 2 ≤
      p (seen V T) * log 2 + (Flat.width (s ∪ t) - Flat.width s) * log (Nat.card X) + δ := by
  obtain ⟨i, hi⟩ := hs
  -- Read x using site i to extend it to the layout indices.
  let x' : V.Space → X := fun z => Quotient.lift x (fun _ _ h => hx i hi h) (z i)
  have x'e (a) : x' (V.encode a) = x a := rfl
  let f (z : V.Space) := (z, fun _ : t => x' z)
  let L := V.layout.prod (Layout.shared (fun j : t => j.val) X)
  have hView : V ⊔ View.copies t x = (L.view.comap f).comap V.encode := by
    ext j a b
    simp only [View.rel_sup, View.rel_copies, View.rel_comap, L, f, Layout.rel_view,
      Layout.rel_prod, View.rel_layout_encode, Layout.shared, Layout.rel_pi, Layout.rel_atom,
      x'e]
    constructor
    · rintro ⟨h, g⟩
      refine ⟨h, ?_⟩
      rintro k rfl
      exact g k.property
    · rintro ⟨h, g⟩
      exact ⟨h, fun hj => g ⟨j, hj⟩ rfl⟩
  -- Factor the relabeling through V's layout, then attach copies.
  have hpush : View.push f (V.expand T) = fun z =>
      if ∀ j, z.2 j = x' z.1 then V.expand T z.1 else 0 := by
    funext ⟨a, b⟩
    let := Fintype.ofFinite V.Space
    rw [View.push_apply, Finset.sum_eq_single a]
    · simp [f, funext_iff, eq_comm]
    · intro c _ h
      exact ite_eq_right (fun e => h (congrArg Prod.fst e))
    · simp
  rw [View.comap_comap] at hView
  have loc : ∀ j ∈ s, ∀ u v, V.expand T u ≠ 0 → V.expand T v ≠ 0 →
      V.layout.rel j u v → x' u = x' v := by
    intro j hj a b ha hb hab
    obtain ⟨a,rfl,_⟩ := V.expand_apply_ne_zero ha
    obtain ⟨b,rfl,_⟩ := V.expand_apply_ne_zero hb
    rw [x'e,x'e]
    exact hx j hj ((V.rel_layout_encode ..).mp hab)
  filter_upwards [realize rows L (f ∘ V.encode) hView.symm T,
    reveal rows V.layout (V.expand T) x' s t ⟨i,hi⟩ nz loc pos] with p eq fee
  rw [eq,← View.push_push,← View.expand,hpush]
  exact fee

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
  filter_upwards [seat_mono rows forget,holdings rows V.center x s ha (half_pos pos),e] with p a b c
  unfold seat at *
  linarith only [a,b,c]

end Certified.Watch.Direct
end
