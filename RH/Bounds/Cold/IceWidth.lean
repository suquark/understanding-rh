module
public import RH.Bounds.Cold.IceProbe
public import RH.Geometry.Width.Width
public import RH.Bounds.Demand.DemandArray
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Flat.Cap
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)
variable (A : Type) [Finite A] [Nonempty A]

theorem exact_header (s : Finset Plane) (hs : s.Nonempty) :
    ∀ᶠ u in G, b.val u (header k s A) = Flat.width s * log (Nat.card A) := by
  refine (b.header_bound A s hs).and ?_ |>.mono fun _ h => le_antisymm h.1 h.2
  apply b.closed.le (f:=.fixed (Flat.width s * log (Nat.card A))) (g:=.var (header k s A))
  intro δ hd
  have lower := eventually_map.mp (Width.lower A b.width_reading s hs hd)
  filter_upwards [lower] with u hu
  rw [b.score_pos u (Raw.label_ne k _ A), div_mul_cancel₀ _ logTwo.ne'] at hu
  exact hu

lemma score_price (L : Layout Plane E) (T : E → k) (nz : T ≠ 0) (u : Ω) :
    b.score u (Raw.of L T).obj * log 2 = b.toFamily.real L T u := by
  rw [b.score_pos u (Raw.obj_ne.mpr nz),div_mul_cancel₀ _ logTwo.ne',
    b.toFamily.on_live _ _ nz]
  rfl

lemma score_center [Nonempty E] (V : View Plane E) (u : Ω) :
    Direct.valueAt (b.score u) V = b.center V u :=
  b.score_price V.center.layout _ (center_live V) u

lemma score_shared {I : Type} [Fintype I] [Nonempty I] (a : I → Plane)
    (X : Type) [Finite X] [Nonempty X] :
    ∀ᶠ u in G, b.score u (Raw.label k a X).obj * log 2 =
      Flat.width (Finset.univ.image a) * log (Nat.card X) := by
  let s := Finset.univ.image a
  have h : Set.range a = Set.range (Subtype.val : ↥s → Plane) := by ext; simp [s]
  filter_upwards [b.score_res (Raw.label_drop (X:=X) k h.le),
    b.score_res (Raw.label_drop (X:=X) k h.ge),b.exact_header X s (Finset.univ_nonempty.image a)]
    with u l r e
  rw [le_antisymm l r,b.score_pos u (Raw.label_ne k _ X),div_mul_cancel₀ _ logTwo.ne']
  exact e

/-- The same four finite comparisons suffice in the residue field.
No new optimization or enlargement of the price filter is used. -/
theorem table : Direct.Table (G.map b.score) where
  res := b.width_reading.res
  mul := b.width_reading.mul
  label a X _ _ _ hd := by
    apply eventually_map.mpr
    filter_upwards [b.score_shared a X] with u eq
    rw [eq,sub_self,abs_zero]
    exact hd.le
  mix x f g α β a' b' hab δ hd := by
    apply eventually_map.mpr
    by_cases h : x = 0
    · simp [h,hd.le]
    obtain ⟨r,rfl⟩ := x.exists_rep
    have nr := Raw.obj_ne.mp h
    have ln : 0 < log 2 := logTwo
    have ht : β ∈ Set.Icc (0:ℝ) 1 := ⟨b',by linarith only [a',hab]⟩
    filter_upwards [b.toFamily.convexWithin r.lay r.val nr f g ht (mul_pos hd ln)] with u e
    apply le_of_mul_le_mul_right _ ln
    rw [add_mul,add_mul,mul_assoc α,mul_assoc β,
      ← Raw.map_obj,← Raw.map_obj,← Raw.map_obj]
    simp only [Raw.map,b.score_price _ _ nr]
    rw [show α = 1 - β from eq_sub_of_add_eq hab]
    exact e

theorem center_copies_width (s : Finset Plane) :
    ∀ᶠ u in G, b.center (View.copies s (id : A → A)) u =
      (Cell.hull s).width * log (Nat.card A) := by
  let t := insert (0:Plane) s
  have ht : t.Nonempty := Finset.insert_nonempty ..
  have e : (View.copies s (id : A → A)).center = View.copies t id := by
    ext
    simp only [View.rel_center, View.rel_copies, id_eq, t, Finset.mem_insert, or_imp]
    exact and_comm
  filter_upwards [b.exact_header A t ht] with u price
  rw [← b.score_center]
  unfold Direct.valueAt Direct.seat
  rw [e,seen_copies k ht A,b.score_pos u (Raw.label_ne k _ A),
    div_mul_cancel₀ _ logTwo.ne',Cell.width_hull]
  exact price

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
