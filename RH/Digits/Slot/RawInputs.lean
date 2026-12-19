import RH.Digits.Addition.RawLoop
import RH.Digits.Addition.Estimates

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation.LowSensors Observation DigitSum
open PriceDescent.Window Thermal.Witness Resonance
open ResidueGrowth

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}

namespace ResidueGrowth.Ordinary

theorem extent (s : Scale Q.q sa) {A : ℕ} (h : s.b = base sa.J A) :
    s.m = length sa.J A ∧ s.N = depth sa.J A ∧ shift < s.m ∧
    extraFor (Module.finrank ℚ ℚ) shift 1 43 = pad := by
  have hm : s.m = length sa.J A := by rw [s.m_eq,h]; rfl
  have hn : s.N = depth sa.J A := by rw [Scale.N,hm,h]; rfl
  have hj := sa.J_large
  have ht : shift < s.m := hm.symm ▸ (show shift < length sa.J A from
    (buffer_ok (A:=A) (show 0 < sa.J by omega)).1)
  refine ⟨hm,hn,ht,?_⟩
  rw [Module.finrank_self]
  rfl

private theorem cost_floor (D k : ℕ) (h : 6 + 34*D ≤ k) :
    (8*1)^2*(2^34)^D ≤ (2:ℕ)^k := by
  have l := Nat.pow_le_pow_right (n:=2) (by decide) h
  rw [pow_add,pow_mul] at l
  exact l

theorem setup (Q : DigitPrime ℚ)
    (hq : Q.q = q) (hh : Q.h = 1) (hv : Initial.height Q ≤ (43:ℕ))
    (s : Scale Q.q sa) {A : ℕ} (hb : s.b = base sa.J A) :
    (pad:ℝ)*Q.c + Q.C ≤ s.m*Q.c ∧
      Fits Q digitExponent ⟨shift,pad⟩ s := by
  let : IntegralChart ℚ := rationalChart
  have hj : 0 < sa.J := lt_of_lt_of_le (by decide : 0 < 100000) sa.J_large
  have bound : pad + 1 ≤ s.m := by
    rw [s.m_eq,hb]
    exact (base_room (A:=A) hj).1
  have huge : 1000000 ≤ Q.q := by rw [hq]; decide
  have slack : Q.C ≤ Q.c := by
    have low : 11 ≤ Q.c := by
      rw [DigitPrime.c,digitCost,Module.finrank_self,Nat.cast_one,div_one]
      exact log_eleven huge
    unfold Initial.height at hv
    push_cast at hv
    linarith only [low,hv,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have width : (pad:ℝ)*Q.c + Q.C ≤ s.m*Q.c := by
    have he : (pad:ℝ)+1 ≤ s.m := by exact_mod_cast bound
    linarith only [slack, mul_le_mul_of_nonneg_right he Q.c_pos.le]
  have hC : Q.C ≤ (43:ℕ) := (le_add_of_nonneg_left Q.c_pos.le).trans ((Initial.height_ge Q).trans hv)
  have cut := clock_bound Q hq hh s hb
  obtain ⟨clock,_,_⟩ := Clock.Upgrade.size_spec Q huge hC s (exponent+2) _ (max_le_iff.mp cut).2
  have cost : (8*Module.finrank ℚ ℚ)^2*(2^34)^(Clock.Upgrade.D (exponent+2)) ≤ shift := by
    rw [Module.finrank_self,shift]
    exact cost_floor (Clock.Upgrade.D (exponent+2)) 10000000 (show 6 + 34*200003 ≤ 10000000 by decide)
  exact ⟨width,fits_at_offset_from Q shift pad s width (by omega) (by decide) clock cost⟩

end ResidueGrowth.Ordinary
end
