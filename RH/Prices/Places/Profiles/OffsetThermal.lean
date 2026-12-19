module
public import RH.Prices.Places.Sampling.JDebit
public import RH.Bounds.PrimePowers.Readout.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
open Window

/-- After two changes of scale the local reading has multiplier t = ab
and all positions have been divided by t. Apply the ceiling there and
the global dilation estimate with the inverse factor. -/
theorem returns {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (Z : Kit K) (v : Track K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (uv' : IsNonarchimedean (Heat.av v.val.isNonarchimedean ha)) :
    CeilingOn Z v.val
      (Heat.family uv' hb (Heat.family v.val.isNonarchimedean ha (varying Z (iso K) v))) := by
  intro X _ L T nz integr δ hd
  let t := a*b
  have ht : 0 < t := mul_pos ha hb
  have hp := div_pos (half_pos hd) ht
  let M := L.map (t⁻¹ • ·)
  have cap := moving Z (iso K) v M T nz integr hp
  have scale := Column.ray t⁻¹ Z (ticket L T) (inv_nonneg.mpr ht.le) hp
  rw [← forget Z,eventually_map] at scale
  have first : ((a⁻¹ • ·) ∘ (b⁻¹ • ·) : Plane → Plane) = (t⁻¹ • ·) := by
    funext x
    simp only [Function.comp_apply,smul_smul,t,mul_inv]
  filter_upwards [cap,scale] with u fee ray
  rw [Heat.measure uv' hb _ _ _ nz,Heat.measure _ ha _ _ _ nz,
    ← Layout.map_comp,first,← mul_assoc,mul_comm b a]
  change (varying Z (iso K) v).real M T u ≤ u.2.H (ticket M T) + δ/2/t at fee
  change u.2.H (ticket M T) ≤ t⁻¹ * u.2.H (ticket L T) + δ/2/t at ray
  have bound := mul_le_mul_of_nonneg_left (fee.trans (add_le_add_left ray _)) ht.le
  rw [mul_add,mul_add,mul_inv_cancel_left₀ ht.ne',mul_div_cancel₀ _ ht.ne',add_assoc,add_halves] at bound
  exact bound

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
