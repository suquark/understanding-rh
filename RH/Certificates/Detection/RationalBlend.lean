-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Detection.RationalCarry
import Mathlib.Tactic.Linarith

/-! Print the two rational coefficients exactly. Only the sites
are rounded, so the sole approximation is a displacement. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]

namespace Price
variable {G : Filter (Unified.Row K)} (h : Price G)
include h

theorem blend {A : Type} [Nonempty A] (x : Obj K A) (f g : A → Plane)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ u in G,
      u.H (Obj.map (site n) (Obj.map ((a:ℝ) • f + (b:ℝ) • g) x)) ≤
        (a:ℝ) * u.H (Obj.map (site n) (Obj.map f x)) +
        (b:ℝ) * u.H (Obj.map (site n) (Obj.map g x)) + δ := by
  let F n := site n ∘ ((a:ℝ) • f + (b:ℝ) • g)
  let U n := (a:ℝ) • (site n ∘ f) + (b:ℝ) • (site n ∘ g)
  have hu : ∀ n i, fixed (U n i) :=
    fun n i => grid_sum (grid_scale a (grid_site n (f i)))
      (grid_scale b (grid_site n (g i)))
  have lim (i) : Tendsto (fun n => dist (F n i) (U n i)) atTop (𝓝 0) := by
    have l₁ := approaches ((a:ℝ) • f i + (b:ℝ) • g i)
    have l₂ := ((approaches (f i)).const_smul (a:ℝ)).add ((approaches (g i)).const_smul (b:ℝ))
    simpa only [F,U,Function.comp_apply,Pi.add_apply,Pi.smul_apply,dist_self] using l₁.dist l₂
  filter_upwards [h.move x F U (fun _ _ => grid_site ..) hu lim hd] with n le
  obtain ⟨c₀,u,xh,yh,mi⟩ := RationalRead.RawMove.pair h.w x (site n ∘ f) (site n ∘ g)
    (fun _ => ⟨grid_site ..,grid_site ..⟩)
  have cmd : (Request.blend c₀ u a b).emit = some
      (.le (.var (RationalRead.RawMove.relocate c₀ (a • c₀.site + b • u)))
        (.plus (.mul a (.var c₀)) (.mul b (.var (RationalRead.RawMove.relocate c₀ u))))) := by
    rw [Request.blend,Request.emit,ite_eq_left (And.intro ha (And.intro hb hs))]
  filter_upwards [le,h.ask _ cmd] with u h₁ h₂
  simp only [Test.le_ok,sub_nonpos,Lin.eval,Function.comp_apply,mi,xh,yh] at h₂
  rw [Obj.map_map,Obj.map_map,Obj.map_map]
  exact h₁.trans (add_le_add_left h₂ _)

end Price

end ExactPrice.RationalOnly
end
