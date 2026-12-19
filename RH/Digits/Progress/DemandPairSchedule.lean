module
public import RH.Digits.Labels.ResidueRows
public import RH.Digits.Corrections.Evaluate.ClockJob
public import RH.Digits.Corrections.Expansion.DemandPairJobs
public import RH.Digits.Corrections.Expansion.TurnIssue
public import RH.Digits.Corrections.Expansion.UpgradeOn
public import RH.Digits.Progress.DemandPairAdvance
public import RH.Digits.Sharing.DemandPairInitial
public import RH.Digits.Rows.RowBook
public import RH.Digits.Progress.DemandPairLedger
public import RH.Bounds.Pullback.PullCarrier
public import RH.Prices.Places.Extension.PrimeBase
public import RH.Bounds.Lower.DemandBasic
public import RH.Bounds.Cold.IceCuts
import RH.Digits.Arithmetic.Residue
public import RH.Digits.Progress.UnboundedOn
import RH.Digits.Arithmetic.Basic
import RH.Digits.Comparison.FrameGrid
import RH.Digits.Comparison.FrameExistence

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Filter Primes Resonance Certified Certified.Watch Thermal.Witness
open NumberField PriceDescent.Window Real OAI.NumberTheory.Transcendence.Tensor
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) {sa : ScaleParams}

variable {Ω : Type*} {G : Filter Ω}

def ReadStep (Q : DigitPrime ℚ) (J : Ice G (ZMod Q.q)) : Prop :=
  ∀ {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {n : ℕ}
    {F : Type} [Finite F] [Nonempty F] {W : View Plane F}
    {o z : Fin n → F → 𝓞 ℚ} {L : Ω → ℝ},
    J.balance Q d W o L (n * (4 / d.R)) →
    (∀ i, W.Knows Q.q (fun t => Q.red (d.j + 1) (z i t - Q.step d.j * o i t)) (fun P => max (P 0) 0)) →
    ∀ {E : Type} [Finite E] [Nonempty E] (V : View Plane E) (w : Fin n → E → 𝓞 ℚ),
      ∀ᶠ u in G, J.maskCost V (residue Q d.j w) (ReadFrame.atDepth s.N).shares u +
        (n * (apertureMass * log Q.q - d.τ * penalty Q) + (L u - J.center W u)) ≤
        J.maskCost (V.prod W)
          (residue Q (d.j + 1) (fun i s => w i s.1 + z i s.2)) (ReadFrame.atDepth s.N).shares u +
          1/((s.N^2:ℕ):ℝ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
