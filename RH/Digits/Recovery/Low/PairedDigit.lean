module
public import RH.Digits.Labels.ResidueRows
public import RH.Bounds.Cold.PairedRead
public import RH.Digits.Recovery.Signals.PulseAt

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes NumberField OAI.NumberTheory.Transcendence.Tensor Filter PriceDescent.Window
variable {Ω : Type*} {G : Filter Ω}

namespace Resonance
open Reflection.Mirror Birth
def DigitFee {q : ℕ} [Fact q.Prime] {sa : ScaleParams} {s : Scale q sa}
    (d : Digit s) (n : ℕ) (J : Ice G (ZMod q)) : Prop :=
  ∀ p : Params q, p.k = (if d.low then s.m else q) → p.B = d.R → ∀ᶠ u in G,
    n * (Real.log q * (mirrorRate - 5 / p.T)) ≤
      J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1,1] permuted) u -
      J.center (baseView q n p.Ssites p.Kinsites) u

def DigitNeeds {q : ℕ} [Fact q.Prime] {sa : ScaleParams} (s : Scale q sa)
    (t n : ℕ) (J : Ice G (ZMod q)) : Prop :=
  ∀ d : Digit s, d.pad.val = t → DigitFee d n J
end Resonance

def PriceDescent.Window.Ice.balance {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    (Q : DigitPrime K) (J : Ice G (ZMod Q.q))
    {sa : ScaleParams} {s : Scale Q.q sa} (d : Digit s)
    (V : View Plane E) {n : ℕ} (o : Fin n → E → 𝓞 K) (L : Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ u in G, n * (d.τ * apertureMass * Real.log Q.q) + d.τ * (L u - J.center V u) ≤
    J.maskCost V (fun e i => Q.res (o i e)) (scaleSites (ReadFrame.atDepth s.N).shares d.τ) u + ε

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
structure FiniteDigit (Q : DigitPrime K)
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s)
    {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (lows : ι → Low Q E) {n : ℕ} (o z : Fin n → E → 𝓞 K) (J : Ice G (ZMod Q.q)) : Prop where
  listed : DigitLabels.Printed V
  source : Nonempty (LowPoints s.L lows)
  low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (100*C))
  height (i : Fin n) (e : E) :
    WidthLE (z i e) (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * Real.log d.R ^ C)
  tag : Activation.LowSensors.middle (Q:=Q) s V lows z
  balance : Resonance.DigitFee d n J →
    J.balance Q d (V.withLows lows) o (fun u => J.center V u + charge lows) (n * (4 / d.R))
  peel (i : Fin n) :
    (V.withLows lows).Knows Q.q (fun e => Q.red (d.j + 1) (z i e - Q.step d.j * o i e)) (fun P => max (P 0) 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
