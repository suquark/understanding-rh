-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Upper.ChillSettle
public import RH.Prices.Places.Projection.ResidueMetric
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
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

/-- A common label is already a zero-one integral lift. Use the upper
bound on that very global column before constructing the residue family. -/
lemma headers : Headers b.lock Prod.snd := by
  intro s _ A _ _ δ hd
  let L := Layout.shared (Subtype.val : s → Plane) A
  let T := shared s A (𝓞 ℚ)
  have down : b.ρ ∘ T = shared s A (ZMod p) := by
    ext i; simp only [Function.comp_apply,T,shared]; split <;> simp
  have up : b.j ∘ T = shared s A K := by
    ext i; simp only [Function.comp_apply,T,shared]; split <;> simp
  have nz : b.ρ ∘ T ≠ 0 := by
    rw [down]
    obtain ⟨a⟩ := ‹Nonempty A›
    exact Function.ne_iff.mpr ⟨fun _ => a,by simp [shared]⟩
  have under := b.under_residue (L:=L) nz (half_pos hd)
  have price := Probe.base b.Z s A (half_pos hd)
  rw [← b.recover,eventually_map] at price
  simp only [down,up] at under
  filter_upwards [under,price] with z h e
  exact h.trans ((add_le_add_left e _).trans_eq (by ring))

def family : Family b.lock (trivAV (ZMod p)) (id : Plane → Plane) := by
  refine b.local_rule.calibrated (fun s _ => Width.nonnegative s) b.headers ?_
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
