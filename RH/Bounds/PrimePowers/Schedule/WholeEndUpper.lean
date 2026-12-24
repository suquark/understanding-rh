import RH.Bounds.PrimePowers.Readout.SingleIncome
import RH.Bounds.PrimePowers.Readout.SingleRecovery
import RH.Bounds.PrimePowers.Readout.SingleLines
import RH.Digits.Recovery.BinomialFit
import RH.Digits.Recovery.PaymentEnd
import RH.Digits.Assembly.WholeGoal

/-! At the ordinary price the arithmetic rows pay all but one explicit
part of the charge. At the residue price, completing the copies costs
that same part and a remainder tending to zero. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Activation Unified.Observation Disk.Binary
open scoped Classical

namespace UniformDigits.Whole.End.Single
open BinaryCompute BinomialRead
open BinaryAngles (Idx)

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] {Z : Kit K} {j : 𝓞 ℚ →+* K}
    [NeBot (plus Z)] {η : 𝓞 ℚ →+* ZMod 2}
    {Ω : Type*} {G : Filter Ω} (D : Paired Z j η G)
    {outer core B : Band} {H : ℕ}

set_option maxHeartbeats 1800000 in
theorem no_initial (v : Params) (hp : 2^128 ≤ v.P) (bill : balance v D)
    (initial : Initial v.J v.t outer core B)
    (ready : RampSingleBand.Ready v.J v.t core B H)
    (ht : BinaryExchange.firstIndex v.J extra ≤ v.t)
    (hc : outer.card ≤ v.m^3) : False := by
  let n := OnePeriod.block v
  have hn : 0 < n := OnePeriod.block_pos v
  let r := BinaryExchange.regular v initial.regular
  let A := plan v n r
  let w := m v.J v.t + extra
  let b := ∑ j : Index v, BinaryFanPaid.budget (atPosition v j) n
  let E (t : ℝ) := ∑ i, (A i).gap t
  refine BinomialRead.incompatible D (table v n) (full v n)
    (Rows.mask A n w H)
    (letters (𝓞 ℚ) (Rows.signal A n w (x v n) (y v n) ∘ Sigma.fst)
      (Rows.number A n w ∘ Sigma.fst)) b E hn (bill hp) ?_
        (recovery v n r D.sheet η H)
  let φ := Rat.castHom K
  rw [BinaryUpper.same_inclusion φ j]
  have price := shared v n r Z φ hc
  have refund : (v.m:ℝ)^2*(v.b:ℝ)^60 = (m v.J v.t:ℝ)^2*(Disk.Binary.b v.t:ℝ)^60 := by
    rw [BinaryExchange.size_eq v,BinaryExchange.base_eq v]
  rw [refund] at price
  have src : BinaryExchange.Supply (m v.J v.t) core (table v n) (masks v n r)
      (fun i a => (y v n i a : 𝓞 ℚ)) (rad v/2) := by
    rw [←BinaryExchange.size_eq v]
    exact BinaryExchange.Supply.of_joint ((lines v n r).joint (rad_pos v))
  have sz := BinaryExchange.at_index v.large ht
  have installed := Rows.install A n H (table v n) (x v n) (y v n)
    initial ready v.large sz Z φ src price (output_range v n) (x_left v n)
  filter_upwards [eventually_gt_atTop (0:ℝ),installed] with t ht' hi
  have low := BinomialRead.initial Z φ (table v n) (plan v n r) (x v n) ht'
  rw [charge] at low
  refine (hi.trans low).mono ?_
  change 2*(n:ℝ)+1/4 + (b-E t+_) ≤ b-E t+(3*n+1/4)
  linarith only [excess v n r hc, Nat.cast_nonneg (α:=ℝ) n]

end UniformDigits.Whole.End.Single
end
