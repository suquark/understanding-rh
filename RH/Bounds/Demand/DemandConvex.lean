-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.Demand.DemandChord
public import RH.Digits.Labels.Holds

/-! A label copied at an intermediate position is free whenever both
    endpoints are free. Allow an extra finite observation during induction. -/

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
def seat (p : Obj K Plane → ℝ) (V : View Plane E) := p (seen V (1 : E → K)) * log 2
def valueAt (p : Obj K Plane → ℝ) (V : View Plane E) := seat p V.center

lemma raw {L : Layout Plane E} {M : Layout Plane F} {T : E → K} {U : F → K}
    (h : L.Res T M U) :
    ∀ᶠ p in G, p (Raw.of M U).obj ≤ p (Raw.of L T).obj :=
  rows.res (Obj.res_obj.mpr h)

lemma realize {V : View Plane E} (L : Layout Plane F) (f : E → F)
    (h : L.view.comap f = V) (T : E → K) :
    ∀ᶠ p in G, p (seen V T) = p (Raw.of L (View.push f T)).obj := by
  have lo := View.ires_to_expand (⊤ : Subring K) T L f h.ge
  have hi := View.ires_of_expand (⊤ : Subring K) T L f h.le
  filter_upwards [raw rows lo.res, raw rows hi.res]
    with p a b
  exact le_antisymm a b

lemma placed {S : Type} (V : View S E) (q : S → Plane) (T : E → K) :
    ∀ᶠ p in G, p (seen (V.map q) T) = p (Obj.map q (Raw.of V.layout (V.expand T)).obj) := by
  rw [← Raw.map_obj]
  exact realize rows (V.layout.map q) V.encode
    (by rw [Layout.view_map,View.comap_map,View.comap_encode]) T

lemma seat_mono {V W : View Plane E} (h : V ≤ W) :
    ∀ᶠ p in G, seat p V ≤ seat p W := by
  have r := View.ires_mono (⊤ : Subring K) 1 h
  filter_upwards [raw rows (Layout.IRes.res r)] with p a
  exact mul_le_mul_of_nonneg_right a (log_nonneg (by norm_num))

variable {X : Type}

lemma split (V : View Plane E) (x : E → X) (s t : Plane)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, seat p (V ⊔ View.copy (a • s + b • t) x) ≤
      a * seat p (V ⊔ View.copy s x) + b * seat p (V ⊔ View.copy t x) + δ := by
  let W := V.map (Sum.inl : Plane → Plane ⊕ Unit) ⊔ (View.copy () x).map Sum.inr
  let u (z : Plane) := Sum.elim (id : Plane → Plane) (fun _ : Unit => z)
  have eq (z) : W.map (u z) = V ⊔ View.copy z x := by
    unfold W
    rw [View.map_sup,View.map_map,View.map_map,View.map_copy,
      show u z ∘ Sum.inl = id from rfl,View.map_id]; rfl
  have law (i) : u (a • s + b • t) i = a • u s i + b • u t i := by
    cases i <;> simp [u,← add_smul, sum]
  have at_mix : u (a • s + b • t) = a • u s + b • u t := funext law
  let r := (Raw.of W.layout (W.expand (1:E → K))).obj
  have ln : 0 < log 2 := by positivity
  unfold seat
  rw [← eq,← eq,← eq]
  filter_upwards [rows.mix r (u s) (u t) ha hb sum (div_pos pos ln),
      placed rows W (u s) 1,placed rows W (u t) 1,placed rows W (u (a • s + b • t)) 1] with p e j k m
  rw [j,k,m,at_mix]
  have z := mul_le_mul_of_nonneg_right e ln.le
  rw [add_mul,add_mul,div_mul_cancel₀ _ ln.ne',mul_assoc,mul_assoc b] at z
  exact z

end Certified.Watch.Direct
end
