module
public import RH.Primes.Bands.Scale
public import RH.Bounds.Reading.CoverSector
public import RH.Digits.Rows.RowStart
public import RH.Digits.Rows.RowReady
public import RH.Digits.Comparison.ComparisonOn
public import RH.Prices.Station.TrialMap
public import RH.Digits.Recovery.Low.PairedSites
import all RH.Digits.Progress.CarryOn
import all RH.Digits.Addition.Carry
import RH.Digits.Arithmetic.Residue
import RH.Digits.Arithmetic.Box
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Activation.LowSensors Observation
open PriceDescent.Window Thermal.Witness Resonance 
variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K] 
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}
  {E ι : Type} [Finite E] [Fintype ι] {V : View Plane E}
  {a : ι → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

/-- Only the paired residue table is read by the induction. The
    ordinary comparison is a separate estimate for the same V. -/
structure ProgressPair (s : Scale Q.q sa)
    (D : ℕ) (plan : Plan) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 ℚ) (J : Ice G (ZMod Q.q)) : Prop where
  written : ∃ t : RowBook E ι n, t.Presents s.L V lows y w
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ (100*D))
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (outputWidth Q plan s.m)
  width (i e) : WidthLE (w i e) (accWidth Q plan s j)
  tag : Activation.LowSensors.middle (Q:=Q) s V lows (w-y)
  price : ∀ᶠ u in G, n * quota Q plan s j ≤
      J.center (V.withFinal lows y) u - J.center V u - charge lows +
      J.maskCost (V.withFinal lows y) (residue Q j w) r.shares u

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Activation.LowSensors Observation
open PriceDescent.Window Thermal.Witness Resonance 
variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K] 
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}
  {E ι : Type} [Finite E] [Fintype ι] {V : View Plane E}
  {a : ι → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

private lemma ProgressPair.admissible (prog : ProgressPair s D plan (ReadFrame.atDepth s.N) s.N V a y w J)
    (hr : (ReadFrame.atDepth s.N).Good)
    (C : ℕ) (hC : 100*D + 3 ≤ C) :
    AdmissibleOn Q s C plan.extra (DigitLabels.sites V s.N (horizontal prog.width)) (fun i => (a i).comap Prod.fst)
      (fun i => y i ∘ Prod.fst) := by
  have hclose : V.comap Prod.fst ≤ (DigitLabels.sites V s.N (horizontal prog.width)).center :=
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  refine ⟨(prog.low.pull hclose).mono ?_ ?_, fun i z => prog.output i z.1, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ (100*D) := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  intro _ b
  exact pass_shares prog.width hr prog.has prog.tag b

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
