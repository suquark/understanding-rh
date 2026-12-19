module
public import RH.Digits.Residues.Propagation.UView
public import RH.Digits.Residues.Propagation.USecant
import all RH.Digits.Recovery.Circuits.Realization

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Filter PriceDescent.Window Probes
open Primes NumberField Reflection.Mirror Birth
open scoped Classical
variable {Ω : Type*} {G : Filter Ω}

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (J : Ice G (ZMod Q.q))

theorem rows_price : PriceAt Q J := by
  intro sa s d n p hn D fee h r
  have hm : ∀ᶠ u in G, n * (Real.log Q.q * mirrorRate - (p.B ^ 110)⁻¹) ≤
      J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) u -
      J.center (r.star D) u := by
    filter_upwards [fee p h.k h.B, r.joint_rows J D] with u hpr j
    have ne := le_sub_iff_add_le.mp ((Realization.mirror_error p n mirrorRate).trans
      (sub_le_sub hpr le_rfl))
    linarith only [ne,j.2]
  have pb : 0 < p.B := p.B_pos
  have b₁ : 2 ≤ p.B := by linarith only [p.B_ge]
  have small : p.B * 2 ≤ p.B ^ 120 :=
    (mul_le_mul_of_nonneg_left b₁ pb.le).trans ((sq p.B).ge.trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ p.B) (by decide)))
  have div : (n:ℝ) / p.B ^ 120 ≤ (n:ℝ)/p.B/2 := by
    rw [← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) small
  have loss := read_secant h.secant h.τ d.τ_le_one (r.reduced_pulse D)
    s.N (s.m_pos.trans_le s.m_le_N) hm (ε:=(n:ℝ)/p.B/2) (by positivity)
  unfold PriceDescent.Window.Ice.balance
  rw [← h.B]
  filter_upwards [loss,r.joint_rows J D] with u hsat hjoin
  have hτ := (mul_le_of_le_one_left (show 0 ≤ (n:ℝ)/p.B^120 by positivity) d.τ_le_one).trans div
  change n * (d.τ * apertureMass * Real.log Q.q - p.B⁻¹) ≤
    J.maskCost (r.star D) (fun e i => Q.res (r.o i e)) (scaleSites (ReadFrame.atDepth s.N).shares d.τ) u +
      (n:ℝ)/p.B/2 at hsat
  have a := mul_le_mul_of_nonneg_left hjoin.1 d.τ_pos.le
  simp only [div_eq_mul_inv] at hτ a hsat ⊢
  linear_combination hsat + hτ + a
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
