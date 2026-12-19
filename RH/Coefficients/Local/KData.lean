module
public import RH.Prices.Places.Sampling.JHot
public import RH.Coefficients.Family.SectorFamilyReturn
public import RH.Bounds.PrimePowers.Balance.SectorBill
public import RH.Tensor.Scalars.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
open Activation Graded Gain Primes Bose.Paper Panel Window
variable {K : Subfield ℂ} [NumberField K]
variable {B : Type} [Field B] {Ω : Type*} {G : Filter Ω} {v : FinPlace ℚ}
  {L : Type} [Fintype L]

namespace Source
variable {w : AbsoluteValue B ℝ} (i : ℚ →+* K) (u : FinPlace K) (e : u.resPrime = v.resPrime)
    (j : K →+* B) (D : LocalData v.whole B v.resPrime.val)
    (agree : j.comp (i.comp v.whole.subtype) = D.φ)
    (hv : IsNonarchimedean w) (same : ∀ x, w (j x) = u.abv x)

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

variable [Fact v.resPrime.val.Prime] {t : ℝ} (ht : 0 < t)
include e agree same in
theorem scalar : D.Scalar t (Heat.av hv (div_pos D.pos ht))
    (Heat.av (v:=Heat.av hv (div_pos D.pos ht)) (Heat.ultra hv (div_pos D.pos ht))
      (D.fits ht).1) where
  pos := ht
  ultra := Heat.ultra hv (div_pos D.pos ht)
  integral x := by
    rw [← agree]
    apply Heat.heated
    rw [RingHom.comp_apply,same]
    exact integral i u e x
  scaled := Heat.log_av _ _
  hot := by
    have h : w (v.resPrime.val:B) = (v.resPrime.val:ℝ)⁻¹ := by
      rw [← map_natCast j, same,←e,u.abv_resPrime]
    rw [Heat.log_av,h,Real.log_inv]
    ring

end Source

end Certified.RationalRead.LocalBound.FiniteDemand
end
