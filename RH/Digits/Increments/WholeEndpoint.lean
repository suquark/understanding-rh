import RH.Bounds.Cold.IceMany
import RH.Digits.Parameters.UniformPrice

/-! At the far endpoint copy the earlier carry to the fixed site.
There are n binary coordinates, all moved through the same distance. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter UniformPrice
open scoped Classical
namespace UniformDigits.Whole

variable {Ω : Type*} {G : Filter Ω} {E : Type} [Finite E] [Nonempty E] {n : ℕ}

theorem copy_price (J : Ice G (ZMod 2)) (V : View Plane E)
    {X : Type} [Finite X] [Nonempty X] (p : Plane) (g : E → X) :
    ∀ᶠ t in G, J.center (V ⊔ View.copy p g) t ≤ J.center V t + ‖p‖ * Real.log (Nat.card X) := by
  let W := View.copy p (id : X → X)
  filter_upwards [J.center_comap_le (V.prod W) (fun e => (e,g e)), J.center_prod V W,
    J.center_copies_width X {p}] with t h prod price
  rw [View.copies_singleton, Cell.hull_singleton, Cell.width_seg] at price
  change J.center W t = _ at price
  rw [prod,price] at h
  exact h

theorem endpoint (J : Ice G (ZMod 2)) (V : View Plane E)
    (g : E → Fin n → ZMod 2) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ t in G, J.center (V ⊔ View.copy (a • axis) g) t ≤ J.center V t + n*c*a := by
  filter_upwards [copy_price J V (a • axis) g] with t h
  rw [norm_smul, Real.norm_of_nonneg ha, norm_axis, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  unfold c
  linarith only [h]

end UniformDigits.Whole
