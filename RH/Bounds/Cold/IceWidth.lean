module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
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
/-- Specialize the triangle comparison to the residue-field prices. -/
theorem copying : Width.Exposure (G.map b.score) := by
  apply Width.exposure_of_copy b.toFamily b.calibrated b.score
  intro u x
  rw [b.score_pos u (nonZeroDivisors.ne_zero x.property), div_mul_cancel₀ _ logTwo.ne']

variable (A : Type) [Finite A] [Nonempty A]

theorem exact_header (s : Finset Plane) (hs : s.Nonempty) :
    ∀ᶠ u in G, b.val u (header k s A) = Flat.width s * log (Nat.card A) := by
  have gain : Width.Gain (G.map b.score) A := Width.gain_of_exposure b.copying A
  apply b.closed.coe
  intro δ hd
  filter_upwards [eventually_map.mp (Width.upper A b.width_reading gain s hs hd),
    eventually_map.mp (Width.lower A b.width_reading gain s hs hd)] with u hi lo
  have eq : b.score u (Width.tag k s A) * log 2 = b.val u (header k s A) := by
    rw [b.score_pos u (Raw.label_ne k _ A),div_mul_cancel₀ _ logTwo.ne']
    rfl
  rw [← eq,abs_le]
  constructor <;> linarith only [hi,lo]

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
  expose := b.copying
  toReading := b.width_reading
  label a X _ _ _ hd := by
    apply eventually_map.mpr
    filter_upwards [b.score_shared a X] with u eq
    rw [eq,sub_self,abs_zero]
    exact hd.le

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
