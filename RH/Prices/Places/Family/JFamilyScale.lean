module
public import RH.Prices.Places.Family.JLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}
namespace Heat
variable {a : ℝ} (uv : IsNonarchimedean v) (ha : 0 < a)
variable (r : Family G v (id : Plane → Plane))

theorem bounds : Bounds G Flat.width (av uv ha) (rate r a) where
  nn := r.bounds.nn
  bounded x := by
    obtain ⟨d,h⟩ := r.bounds.bounded (send (a⁻¹ • ·) x)
    exact ⟨a*d,h.mono fun _ k => mul_le_mul_of_nonneg_left k ha.le⟩
  scalar x nx := by
    have e : send (a⁻¹ • ·) (PriceDescent.scalar Plane nx) = PriceDescent.scalar Plane nx := by
      unfold PriceDescent.scalar
      rw [mapped]
      have eq : (Layout.subsingle Plane Unit).map (a⁻¹ • ·) =
          Layout.subsingle Plane Unit := by
        ext; simp [Layout.map]
      rw [eq]
    filter_upwards [r.bounds.scalar x nx] with u h
    unfold rate
    rw [e,h,log_av]
  label := label ha r

def family : Family G (av uv ha) (id : Plane → Plane) where
  val := rate r a
  exact := exact uv ha r
  bounds := bounds uv ha r
  channelNear x y J _ _ δ hd := by
    have eq : send (a⁻¹ • ·) (link K x y J) = link K (a⁻¹ • x) (a⁻¹ • y) J := by
      apply Subtype.ext
      change Obj.map _ (Raw.edge K _ _ _).obj = (Raw.edge K _ _ _).obj
      rw [← Raw.map_obj,Raw.map_edge]
    filter_upwards [r.channelNear (a⁻¹ • x) (a⁻¹ • y) J _ (div_pos hd ha)] with u h
    unfold rate
    have h' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne',← abs_of_pos ha,← abs_mul,mul_sub] at h'
    rw [abs_of_pos ha,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      ←mul_assoc,mul_inv_cancel_left₀ ha.ne',←dist_eq_norm] at h'
    rw [eq]
    exact h'

variable {Y : Type} [Finite Y]

lemma measure (L : Layout Plane Y) (T : Y → K) (nt : T ≠ 0) (u : Ω) :
    (family uv ha r).real L T u = a * r.real (L.map (a⁻¹ • ·)) T u := by
  rw [Family.on_live _ _ _ nt,Family.on_live _ _ _ nt]
  rfl

lemma transfer (L : Layout Plane Y) (T : Y → K) (nt : T ≠ 0)
    {c : ℝ} (bound : ∀ i, v (T i) ≤ exp c) (hle : a ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, r.real L T u ≤ (family uv ha r).real L T u + (1-a)*c + δ := by
  filter_upwards [r.dilate_bound L T nt bound ha hle hd] with u h
  rwa [measure _ _ _ _ _ nt]

end Heat
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
