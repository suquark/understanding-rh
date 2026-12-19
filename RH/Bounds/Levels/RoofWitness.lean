module
public import RH.Bounds.PrimePowers.High.RoofInputs
public import RH.Bounds.Levels.RoofApplied
import all RH.Bounds.Levels.LevelAgree
import all RH.Bounds.Levels.LevelStart
public import RH.Bounds.Levels.LevelSource
import all RH.Prices.Places.Sensors.SectorRoster
import all RH.Prices.Places.Profiles.OffsetLineage
public import RH.Bounds.Stage.StageHigh
public import RH.Bounds.Estimates.RateSensor
public import RH.Digits.Comparison.ComparisonOn
import RH.Bounds.PrimePowers.High.Tents
import RH.Bounds.PrimePowers.High.Schedule
import RH.Digits.Arithmetic.Basic
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic
import RH.Bounds.PrimePowers.High.Install

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes Filter Real Activation ExactPrice.Temperatures
open Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

variable {Ω : Type*} {G : Filter Ω} {sa : ScaleParams}

/- The rows and their one-sided lower estimate suffice to generate
the plan, the complete residue list and the temperature. -/
set_option maxHeartbeats 1500000 in
theorem DigitSum.RowBook.low_witness [IntegralChart ℚ] [NeBot (plus Z)]
    (w : ℚ ≃+* K) (Q : DigitPrime ℚ) (sa : ScaleParams) {A : ℕ} (C : ℕ)
    (hA : 0 < A) (hc : sa.c = 1/(2*A))
    (ht : ((1/(16000*A):ℚ):ℝ) = (High.radius sa).inner / 2)
    (a W₀ : ℕ) (hW : (a:ℝ)*Q.c + Q.C ≤ W₀)
    (s : Scale Q.q sa) (D : Paired Z (ints i) Q.res G)
    (hl : LowSensors.lowCut Q.q sa.J C ≤ s.b)
    (hb : High.baseCut A sa.J ≤ s.b) (hu : High.expCut A (Module.finrank ℚ ℚ) W₀ ≤ s.u)
    (aux : AuxSupply Q s.m) (hq : 8 ≤ log Q.q)
    (DH DL : Finset (ℚ × ℚ))
    (hH : s.H.intervals = DH.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (pick : High.History.Select)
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
    let p := aux.prime
    let src := Levels.source rows Q.q s.b s.m p.val sa.J C A (Module.finrank ℚ ℚ)
      pick DL DH
    let pts := proof.lows.points ∘ proof.lows.order.enum
    let speed := proof.lows.speed ∘ proof.lows.order.enum
    let x := src.1.plan Q.q n pts speed rows.data
    let jobs := src.1.orders p.val Q.q s.m pts speed rows.data (fun j e => (y j e).val.num) src.2 n
    (∀ k ≥ src.1.minimum n proof.lows.order.n, Peak.Separated x ∧ Peak.Fixed x jobs k) ∧
      (BandExcess s.b s.m Q.q s.H s.core (Module.finrank ℚ ℚ) dLog →
        High.GridJoint s (Module.finrank ℚ ℚ) (High.slots A s.m aux.prime.val) (log aux.prime.val) pick →
        High.RowEstimate Z i → Peak.Excludes x) := by
  have count : 8000*A ≤ s.m := (max_le_iff.mp hb).1.trans s.b_le_m
  let points := proof.lows
  let table := rows.data
  have listed := proof.listed
  let p := aux.prime
  have hp := aux.lower
  have : Fact p.val.Prime := ⟨p.property⟩
  have hmax : log p.val ≤ 2 * (s.m:ℝ)^2 := aux.upper
  let book := High.History.clusters Q.q s.b s.m p.val (High.slots A s.m p.val)
    A (Module.finrank ℚ ℚ) pick DH
  obtain ⟨r,step,tuned,cover⟩ := LowSensors.simple_start Q sa C s hl lows
  let S := r.sensors lows
  let slopes : ExactPrice.Offset.Roster S :=
    ExactPrice.Offset.Roster.fromLow r points s.b sa.J C step DL hL
  let d := High.bound (High.radius sa)
  let T := High.install (High.shape (High.radius sa)) y S book.hist
  obtain ⟨hd,good,retain,valid,seen⟩ :=
    High.schedule_for_every_pick S y hA hc s count DH hH p.val p.property.one_lt hmax (Module.finrank ℚ ℚ) pick
  let common := Levels.shared_ok hA hc y T book.last good.2.2 valid seen
  let ρ := (Int.castRingHom (ZMod p.val)).comp Rat.integerIndex.toRingHom
  let marks : ExactPrice.Offset.Roster T :=
    ExactPrice.Offset.Roster.history hA hc y slopes book.hist
  let data : {f : S.I → Height // ∀ j, (f j).Matches (S.tent j)} := by
    have spacing := (ExactPrice.Offset.Slopes.lowStep_cast s.b sa.J C).trans step.symm
    exact ⟨from_low r points _ DL,from_low_ok r points spacing DL hL⟩
  obtain ⟨H,inst,height_ok⟩ :=
    Levels.build_ok hA hc y rows.output proof.high slopes data.val book good data.property
  let src := Levels.source rows Q.q s.b s.m p.val sa.J C A
    (Module.finrank ℚ ℚ) pick DL DH
  let sheet := src.1
  have actual : sheet = ExactPrice.FiniteSlopes.project marks H := by
    unfold sheet src Levels.source
    rw [Levels.start_ok proof r s.b sa.J C step DL hL]
    exact inst
  obtain ⟨stable,reject⟩ := Paired.compare_sheet Z w ρ i Q D d hq (by omega) hd hp V lows y T
    table listed marks H height_ok sheet actual src.2
    (fun j => (cover j).mono retain) common width points rich
  exact ⟨stable,fun excess joint estimate => reject
    (estimate Q sa C a W₀ hA hc ht hW s hb hu p DH hH pick joint excess V lows y adm r step tuned)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
