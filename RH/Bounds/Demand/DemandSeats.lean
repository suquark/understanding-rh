-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Demand.DemandExpose

/-! These are finite comparisons of views. Forgetting coordinates
    and duplicating central labels are restrictions. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Width.Reading G)
include rows

variable {E F : Type} [Finite E] [Finite F]

lemma mono {V W : View Plane E} (h : V ≤ W) :
    ∀ᶠ p in G, valueAt p V ≤ valueAt p W :=
  seat_mono rows (View.center_mono h)

lemma pull (V : View Plane E) (f : F → E) :
    ∀ᶠ p in G, valueAt p (V.comap f) ≤ valueAt p V := by
  have step := View.ires_center_comap (⊤ : Subring K) V f 1
  filter_upwards [raw rows (Layout.IRes.res step)] with p le
  exact mul_le_mul_of_nonneg_right le (log_nonneg (by norm_num))

lemma seat_prod [Nonempty E] [Nonempty F] (V : View Plane E) (W : View Plane F)
    (hv : V.Separates) (hw : W.Separates) :
    ∀ᶠ p in G, seat p (V.prod W) = seat p V + seat p W := by
  let T := (1:E → K)
  let U := (1:F → K)
  have nz : seen V T ≠ 0 :=
    Raw.obj_ne.mpr ((hv.expand_eq_zero _).not.mpr one_ne_zero)
  have nu : seen W U ≠ 0 :=
    Raw.obj_ne.mpr ((hw.expand_eq_zero _).not.mpr one_ne_zero)
  have h : (V.layout.prod W.layout).view.comap (Prod.map V.encode W.encode) =
      V.prod W := by ext; simp
  filter_upwards [realize rows _ _ h (tmul T U),rows.mul nz nu] with p a b
  rw [View.push_tmul] at a
  have eq : tmul T U = (1:E × F → K) := by ext; simp [T,U]
  unfold seat
  rw [← eq,a,← add_mul,← b,seen,seen,← Raw.prod_obj]
  rfl

lemma prod [Nonempty E] [Nonempty F] (V : View Plane E) (W : View Plane F) :
    ∀ᶠ p in G, valueAt p (V.prod W) = valueAt p V + valueAt p W := by
  unfold valueAt
  rw [View.center_prod]
  exact seat_prod rows _ _ V.separates_center W.separates_center

omit rows
variable (all : Table G)
include all

lemma copies_width (A : Type) [Finite A] [Nonempty A] (s : Finset Plane) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, |valueAt p (View.copies s (id : A → A)) -
        (Cell.hull s).width * log (Nat.card A)| ≤ δ := by
  rw [Cell.width_hull]
  let t := insert (0 : Plane) s
  have : Nonempty (↥t) := (Finset.insert_nonempty ..).to_subtype
  have eq : (View.copies s (id : A → A)).center = View.copies t id := by
    ext; simp only [t,View.rel_center, View.rel_copies, id_eq, Finset.mem_insert, or_imp]
    exact and_comm
  have image : Finset.univ.image (Subtype.val : ↥t → Plane) = t := by ext; simp
  unfold valueAt seat
  rw [eq,seen_copies K (Finset.insert_nonempty 0 s) A]
  simpa only [image,Width.tag] using all.label (Subtype.val : ↥t → Plane) A pos

end Certified.Watch.Direct
end
