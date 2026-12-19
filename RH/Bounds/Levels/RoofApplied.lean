module
public import RH.Bounds.Assembly.DemandAmplify
public import RH.Bounds.Assembly.DemandPressure
public import RH.Certificates.Detection.RationalDetector
public import RH.Bounds.Assembly.DemandPriority
public import RH.Bounds.Choices.PeakPrice
public import RH.Bounds.Choices.FiniteOnePrecision
public import RH.Prices.Places.Slopes.PlainMain

public import RH.Bounds.Choices.RoofSearch
import all RH.Bounds.Reading.ExactFinal

/-! The input sheet fixes all intercepts and their numbering. Its
minimum temperature suffices for both kinds of residue checks. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.FiniteSlopes
open Temperatures ExactSites

def Sheet.orders {L : Type} (C : Sheet L) {n N : ℕ} (p q m : ℕ) [Fact p.Prime] [Fact q.Prime]
    (sites : Fin N → Finset Coord) (v : Fin N → ℚ)
    (table : DigitLabels.Data L) (z : Fin n → L → ℤ) (arms : List Branch) (d : ℕ) :=
  CommonRow.stages
    (C.main q sites v table z)
    (Thermal.Witness.commonRow p q m N table.labels z arms) d

def Sheet.minimum {L : Type} (s : Sheet L) (n m : ℕ) :=
  startAt s.order (fun j => (s.arm j).height) (n + m)

end ExactPrice.FiniteSlopes
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction ExactPrice.Temperatures
attribute [local implicit_reducible] Bose.map

open Real Unified.Observation
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

variable (w : ℚ ≃+* K)
     {p : ℕ} [Fact p.Prime]
    (ρ : 𝓞 ℚ →+* ZMod p)
    {L : Type} [Fintype L] [Nonempty L]

variable {Ω : Type*} {G : Filter Ω}
include w ρ in
theorem Paired.compare_sheet [NeBot (plus Z)]
    (i : ℚ →+* K)
    (Q : DigitPrime ℚ) (D : Paired Z (ints i) Q.res G) (d : ℝ) {m : ℕ}
    (hq : 8 ≤ log Q.q) (hs : 5 ≤ m) (hd : 125 * |d| ≤ m)
    (hm : Q.q ^ (5*m) ≤ p)
    {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
    (V : View Plane L) (lows : ι → Low Q L) (z : Fin n → L → 𝓞 ℚ)
    (T : Sensors (𝓞 ℚ) L)
    (table : DigitLabels.Data L) (printed : DigitLabels.Shows table.cols V.center)
    (marks : ExactPrice.Offset.Roster T)
    (H : T.I → Height) (hH : ∀ j, (H j).Matches (T.tent j))
    (sheet : ExactPrice.FiniteSlopes.Sheet L)
    (actual : sheet = ExactPrice.FiniteSlopes.project marks H)
    (arms : List ExactPrice.FiniteSlopes.Branch)
    (hlows : ∀ a, T.Covers (lows a).x Q.q (lows a).v)
    (hc : ExactPrice.FiniteSlopes.Common T z p d arms) (hw : ∀ j e, WidthLE (z j e) (2*m*Q.c))
    {band : Primes.Band} (points : LowPoints band lows)
    (lo : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in G, (D.old r).H (centerRaw K V).obj + (charge lows + n * log Q.q - n/128) ≤
        D.sheet.center (V.withFinal lows z) r + ε) :
    let sites := points.points ∘ points.order.enum
    let speed := points.speed ∘ points.order.enum
    let P := sheet.plan Q.q n sites speed table
    let jobs := sheet.orders p Q.q m sites speed table (fun j e => (z j e).val.num) arms n
    (∀ k ≥ sheet.minimum n points.order.n, Peak.Separated P ∧ Peak.Fixed P jobs k) ∧
    ((∀ᶠ k : ℕ in atTop, Costs (plus Z) (chargeRows (ints i) V T k)
      (fun (_:Unit) x => x.H (centerRaw K V).obj) ((3*n+1) + (charge lows+n))) →
      Peak.Excludes P) := by
  let steps := moves marks H
  let sites := points.points ∘ points.order.enum
  let speed := points.speed ∘ points.order.enum
  let signals := fun j e => (z j e).val.num
  let P := sheet.plan Q.q n sites speed table
  have same : P = concretePlan table marks steps points n := by
    rw [show P = sheet.plan Q.q n sites speed table from rfl, actual]
    rfl
  have prices := moves_ok marks H hH V
  constructor
  case right =>
    intro hi
    apply FiniteSheet.upper w P (FiniteSheet.exact_at Z)
    filter_upwards [eventually_gt_atTop (0:ℕ),hi] with k hk cost
    rw [same]
    have pool := listing w Z (ints i) table printed marks steps points n prices k hk
    refine FiniteSheet.high_decision w _ pool ?_ (FiniteSheet.high_input cost)
    intro x
    have lo' := left_fee w table printed marks steps points n x
    rw [laneLoss] at lo'
    have pos : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    linarith only [(abs_le.mp lo').1, ExactPrice.Temperatures.gap, positive,
      pos,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)]
  intro k h
  rw [actual] at h
  have hk : 0 < k := (startAt_pos marks.order.sensor H
    (Nat.add_pos_left (NeZero.pos n) points.order.n)).trans_le h
  have tests := Paired.issued_at Z w ρ i Q D d hq hs hd hm V lows z T table printed marks
    H hH arms hlows hc hw points lo k h
  let jobs := sheet.orders p Q.q m sites speed table signals arms n
  have ready : Peak.Offered jobs k := by
    refine Peak.stage_at _ _ k ?_ n
    intro r
    dsimp only [sites,speed,signals]
    rw [actual]
    exact tests.2 r
  refine ⟨Peak.separated w table printed marks steps points n hq (NeZero.pos n) P same,?_⟩
  change Peak.Fixed P jobs k
  rw [same]
  exact FiniteSheet.low_decision w _ jobs ready
    (listing w Z (ints i) table printed marks steps points n prices k hk)
    (target:=fun x => x.H (centerRaw K V).obj + (charge lows + n * log Q.q - n/128))
    (left_fee w table printed marks steps points n) (FiniteSheet.low_input tests.1)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
