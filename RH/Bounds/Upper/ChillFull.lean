module
public import RH.Bounds.Upper.ChillSettle
public import RH.Prices.Places.Projection.ResidueMetric
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
open Window
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U : X → 𝓞 ℚ} {δ : ℝ}

namespace Sheet
variable (b : Sheet K p)

def family : Family b.lock (trivAV (ZMod p)) (id : Plane → Plane) := by
  refine b.local_rule.calibrated b.base.bounds.nn ?_
  intro x y A _ _ δ hd
  suffices ∀ᶠ z in b.lock, z.2 (link (ZMod p) x y A) = dist x y * log (Nat.card A) by
    filter_upwards [this] with z hz
    rw [hz,sub_self,abs_zero]
    exact hd.le
  apply Patch.same_price
  intro δ hd
  apply b.within (P:=fun t => |t (link (ZMod p) x y A) - dist x y * log (Nat.card A)| ≤ δ)
  refine .of_forall fun n => ?_
  have same : b.j ∘ rep ∘ wire A (ZMod p) = wire A K := by
    ext i; simp only [Function.comp_apply,wire]; split <;> simp
  filter_upwards [(b.heat n).channelNear x y A _ hd] with u h
  change |b.price n u (Live.of (Layout.wire x y A) _ (wires_ne (ZMod p) A)) - _| ≤ _
  rw [b.price_of,pay,same,(b.heat n).on_live _ _ (wires_ne K A)]
  exact h

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
