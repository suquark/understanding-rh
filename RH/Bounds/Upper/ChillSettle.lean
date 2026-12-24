-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.Upper.ChillLaws
public import RH.Prices.Places.Projection.PriceRows
import Mathlib.Tactic.Linarith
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

lemma local_rule : Local b.lock Flat.width (trivAV (ZMod p)) Prod.snd := by
  refine Patch.local_rows _ _ ?_ ?_ ?_
  · intro x y δ hd
    exact b.within (P:=fun w => |w (x*y) - (w x + w y)| ≤ δ) (b.times x y hd)
  · intro x y law δ hd
    exact b.within (P:=fun w => w y ≤ w x + δ) (b.respect law hd)
  · intro x y z c law δ hd
    exact b.within (P:=fun w => w x ≤ max (w y) (w z) + c + δ) (b.binary law hd)

lemma under_residue (nz : b.ρ ∘ T ≠ 0) (hd : 0 < δ) :
    ∀ᶠ z in b.lock, z.2 (Live.of L (b.ρ ∘ T) nz) ≤
      z.1.2.2.H (ticket L (b.j ∘ T)) + δ := by
  have e := div_pos hd (by norm_num : (0:ℝ)<3)
  let x := Live.of L (b.ρ ∘ T) nz
  have cmp : ∀ᶠ z in b.source, b.measured z x ≤
      z.2.2.H (ticket L (b.j ∘ T)) + δ/3 + δ/3 := by
    simp only [source,eventually_bind,eventually_map,measured]
    filter_upwards [b.alongside (L:=L) nz rfl e] with n h
    filter_upwards [h,b.original n L (b.lifted nz) e] with u a h
    exact (sub_le_iff_le_add'.mp (abs_le.mp a).2).trans (add_le_add h le_rfl)
  filter_upwards [Patch.over.eventually cmp,Patch.close e] with z h c
  linarith only [h,(abs_le.mp (c x)).2]

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
