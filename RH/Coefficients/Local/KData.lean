-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Sampling.JHot
public import RH.Coefficients.Family.SectorFamilyReturn
public import RH.Tensor.Scalars.Value
import Mathlib.Tactic.Ring
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
open Activation Graded Gain Primes Bose.Paper Panel Window
variable {K : Subfield ℂ} [NumberField K]
variable {v : FinPlace ℚ}

namespace Source
variable (i : ℚ →+* K) (u : FinPlace K) (e : u.resPrime = v.resPrime)
  (D : LocalData v.whole K v.resPrime.val) (agree : i.comp v.whole.subtype = D.φ)

include e in
theorem integral (x : v.whole) : u.abv (i x.val) ≤ 1 := by
  have du : u.decode.toRingHom.comp i = v.decode.toRingHom := Subsingleton.elim _ _
  have de : u.decode (i x.val) = v.decode x.val := DFunLike.congr_fun du x.val
  have hd := (v.abv_le_one_iff x.val).mp (v.abv_whole_le_one x)
  have : Fact u.resPrime.val.Prime := ⟨u.resPrime.property⟩
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  rw [u.abv_le_one_iff, u.on_fraction, de]
  rw [v.on_fraction] at hd
  simpa only [e] using hd

variable {t : ℝ} (ht : 0 < t)
include e agree in
theorem scalar : D.Scalar t (Heat.av u.isNonarchimedean (div_pos D.pos ht)) (trivAV K) where
  pos := ht
  ultra := Heat.ultra u.isNonarchimedean (div_pos D.pos ht)
  integral x := by
    rw [← agree]
    exact Heat.heated _ _ (integral i u e x)
  cold_log x := by
    by_cases h : x = 0
    · rw [h,map_zero,Real.log_zero]
    · rw [trivAV_eq_one h,Real.log_one]
  hot := by
    have h : u.abv (v.resPrime.val:K) = (v.resPrime.val:ℝ)⁻¹ := by
      rw [← e,u.abv_resPrime]
    rw [Heat.log_av,h,Real.log_inv]
    ring

end Source

/-- The allowance c can be negative. Return to the same unscaled column
on the same row, before taking a supremum over any degree. -/
theorem Probe.covers_column (Z : Kit K) (w₀ : ℚ ≃+* K) (b : Probe.Track K)
    {a : ℝ} (ha : 0 < a) (hb : b.At a) :
    (Probe.varying Z w₀ b ha hb).Covers
      (TrivialFamily.along Z Prod.snd (Probe.forget Z)) 0 := by
  intro X _ M T nz c g δ hd
  filter_upwards [Probe.moving Z w₀ b ha hb M T nz g hd] with u h
  rw [TrivialFamily.along_live _ _ _ _ _ nz, sub_zero, one_mul]
  exact h

end Certified.RationalRead.LocalBound.FiniteDemand
end
