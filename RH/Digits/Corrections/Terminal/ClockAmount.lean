module
public import RH.Digits.Corrections.Terminal.ClockOutput

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {X W E : Type} {n B k : ℕ}

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa} {C : ℕ}
  (b : Upgrade.Batch Q s C n) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n b.p.B)
  {u : b.base.E ≃ E} {ix : X ≃ b.bank.X} {iw : W ≃ b.bank.W}
  {iy : d.Y ≃ b.bits.Bit} {v : b.bits.Fresh ≃ d.Fresh}
  (packet : a.Links b.bank u ix iw) (bit : d.Links b.bits u ix iy v)

variable {U : ℕ} (hU : widthCoordCost K ≤ U)
  (field : (Fan.fieldCut K U : ℝ) ≤ Realization.Q b.p)
  (e : Tree b.p.B b.p.k) (he : Arithmetic.Correct b.p e)
  (g : Data E) (hg : Displays g u b.base.view)
  (gamma : chartIntegral K (Q.β b.p.r) = (Q.q:ℤ)^b.p.r)

open Upgrade.Batch
variable {T : State} (t : Digit s) (ht : ¬ t.low) (f : Hom b.start T)
    (z : T.E → b.Entry → 𝓞 K) (factor : chartIntegral K (Q.step t.j) = (Q.q:ℤ)^t.j)

include gamma factor ht in
theorem multiplier : chartIntegral K (b.u t) = (Q.q:ℤ)^(t.j-b.p.r*b.p.d) := by
  have bound : b.p.r * b.p.d ≤ t.j := b.sz.depth_le _ _ t ht
  have hq : (Q.q:ℤ) ≠ 0 := by exact_mod_cast Q.prime_q.ne_zero
  have p := congrArg (chartIntegral K) (Q.quotPow_mul bound)
  rw [map_mul,map_pow,gamma,factor] at p
  apply mul_right_cancel₀ (pow_ne_zero b.p.d (pow_ne_zero b.p.r hq))
  rw [Upgrade.Batch.u,p,← pow_mul,← pow_add,Nat.sub_add_cancel bound]

def combined : T.E → b.bank.W → Fin n → 𝓞 K :=
  fun y w j => b.combine t (fun l => z y (w,j,l))

include packet bit gamma factor ht in
theorem amount_ok (i : Fin n) (y : T.E) :
    amount Q.q t.j b.p.r b.p.d a d i (u (b.back f y))
        (fun l => chartIntegral K (z y (positions b d iw iy l))) =
      chartIntegral K (b.signal t f (combined b t z) i y) := by
  simp only [amount,signal,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,
    Finset.sum_apply,map_sub,map_mul,map_sum,factor,packet.total_eq b.valid]
  congr 1
  refine total_eq a.tokens iw _ _ ?_
  intro w
  rw [packet.perm_eq]
  simp only [scramble,Function.comp_apply,combined,combine,map_mul,map_sum,
    multiplier b gamma t ht factor]
  congr 1
  refine total_eq d.bits iy _ _ ?_
  intro l
  rw [bit.weight_eq]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
end
