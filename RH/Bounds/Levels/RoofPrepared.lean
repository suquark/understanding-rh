import RH.Bounds.Levels.RoofWitness
import RH.Bounds.Levels.RoofLevel

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical

namespace ExactPrice.Temperatures.Levels.FixedRun

def Stable (t : FixedRun) : Prop :=
  ∀ k ≥ t.k, Peak.Separated t.plan ∧ Peak.Fixed t.plan t.jobs k

theorem Stable.ready {t : FixedRun} (h : t.Stable) : t.Ready :=
  h t.k le_rfl

end ExactPrice.Temperatures.Levels.FixedRun

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes Filter Real Activation ExactPrice.Temperatures
open Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

variable {Ω : Type*} {G : Filter Ω} {sa : ScaleParams}

/- The search uses only the first conclusion. The second can be
applied later, to the same plan, without repeating the construction. -/
set_option maxHeartbeats 950000 in
theorem DigitSum.RowBook.ordinary_stable [IntegralChart ℚ] [NeBot (plus Z)]
    (w : ℚ ≃+* K) (Q : DigitPrime ℚ) (sa : ScaleParams) {A : ℕ} (C : ℕ)
    (hA : 0 < A) (hc : sa.c = 1/(2*A))
    (ht : ((1/(16000*A):ℚ):ℝ) = (High.radius sa).inner / 2)
    (s : Scale Q.q sa) (D : Paired Z (ints i) Q.res G)
    (hl : LowSensors.lowCut Q.q sa.J C ≤ s.b)
    (a W₀ : ℕ) (hW : (a:ℝ)*Q.c + Q.C ≤ W₀)
    (hb : High.baseCut A sa.J ≤ s.b) (hu : High.expCut A (Module.finrank ℚ ℚ) W₀ ≤ s.u)
    (aux : AuxSupply Q s.m) (hq : 8 ≤ log Q.q)
    (DH DI DL : Finset (ℚ × ℚ))
    (hH : s.H.intervals = DH.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (hI : s.core.intervals = DI.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (hL : s.L.intervals = DL.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    {n : ℕ} [NeZero n] {E ι : Type} [Fintype E] [Nonempty E] [Fintype ι]
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 ℚ}
    (rows : DigitSum.RowBook E ι n) (proof : rows.Presents s.L V.center lows y y)
    (adm : AdmissibleOn Q s C a V lows y)
    (width : ∀ j e, WidthLE (y j e) (2*s.m*Q.c))
    (rich : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in G,
      (D.old r).H (centerRaw K V).obj + (charge lows + n * log Q.q - n / 128) ≤
        D.sheet.center (V.withFinal lows y) r + ε) :
    letI : Fact aux.prime.val.Prime := ⟨aux.prime.property⟩
    let run := Levels.fixedAt rows Q.q s.b s.m aux.prime.val sa.J C A DL DI DH
      (Restart.live s Q.prime_q.pos aux.prime.property.one_lt hI)
    run.Stable ∧ (BandExcess s.b s.m Q.q s.H s.core (Module.finrank ℚ ℚ) dLog →
      High.RowEstimate Z i → Peak.Excludes run.plan) := by
  let pick := Restart.shiftAt Q.q s.m aux.prime.val DI (1/(16000*A))
    (Restart.live s Q.prime_q.pos aux.prime.property.one_lt hI)
  obtain ⟨valid,limit⟩ := DigitSum.RowBook.low_witness Z i w Q sa C hA hc
    ht a W₀ hW s D hl hb hu aux hq DH DL hH pick hL rows proof adm width rich
  rw [Module.finrank_self,
    show (fun j e => (y j e).val.num) = rows.output from (funext fun j => funext (proof.high j)).symm] at valid
  refine ⟨valid,fun excess estimate => ?_⟩
  have ruled := limit excess (Restart.single_joint s Q.prime_q.pos aux.prime.property.one_lt hI ht) estimate
  rw [Module.finrank_self] at ruled
  exact ruled

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
