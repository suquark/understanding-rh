module
public import RH.Prices.Places.Slopes.PlainSame
public import RH.Digits.Residues.Costs.ResidueFinal
public import RH.Bounds.PrimePowers.Readout.SmallFee
import all RH.Bounds.Reading.ExactFinal
import RH.Bounds.PrimePowers.Readout.Join
import RH.Digits.Labels.CenteredPrice
public import RH.Prices.Places.Slopes.PlainMain
public import RH.Bounds.Choices.StartCeiling
public import RH.Bounds.Stage.StageHigh
public import RH.Bounds.Assembly.DemandPressure
public import RH.Bounds.Pullback.PullCharge
public import RH.Bounds.Pullback.SmallReserve
public import RH.Certificates.Detection.RationalDetector

/-! All estimates can be read at the same positive integer. Neither the
test nor the box takes a real value of the roof. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction ExactPrice.Temperatures ExactPrice.FiniteSlopes
attribute [local implicit_reducible] Bose.map

open Real Unified.Observation

open ExactPrice.Pullback
open ExactPrice.Offset

def commonRow {L : Type} {n : ℕ} (p q m N : ℕ) [Fact p.Prime]
    (ids : DigitLabels.Labels L) (z : Fin n → L → ℤ) (arms : List Branch)
    (k r : ℕ) : ExactPrice.Residue.Sweep p :=
  let a := SmallBox.maximum ids z
  let Z := DigitInterval.table 0 (SmallBox.countZ q m a)
  let c : ℚ := 1 / ((n:ℚ) + N)
  Secondary.sweep Z arms.get p (smallReserve q m a c) k r

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

variable (w : ℚ ≃+* K)
     {p : ℕ} [Fact p.Prime]
    (ρ : 𝓞 ℚ →+* ZMod p)
    {L : Type} [Fintype L] [Nonempty L]

variable {Ω : Type*} {G : Filter Ω}
include w ρ in
theorem Paired.issued_at [NeBot (plus Z)]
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
    (arms : List Branch)
    (hlows : ∀ a, T.Covers (lows a).x Q.q (lows a).v)
    (hc : Common T z p d arms) (hw : ∀ j e, WidthLE (z j e) (2*m*Q.c))
    {band : Primes.Band} (points : LowPoints band lows)
    (lo : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in G, (D.old r).H (centerRaw K V).obj + (charge lows + n * log Q.q - n/128) ≤
        D.sheet.center (V.withFinal lows z) r + ε)
    (k : ℕ) (hk : startAt marks.order.sensor H (n + points.order.n) ≤ k) :
      Costs (plus Z) (rise (K:=K) V (charge lows + n * log Q.q - n/128)) (chargeRows (ints i) V T k)
        (n * laneLoss Q.q + 1) ∧
      ∀ r : ℕ,
      ((ExactPrice.FiniteSlopes.project marks H).main Q.q
        (points.points ∘ points.order.enum) (points.speed ∘ points.order.enum)
        table (fun j e => (z j e).val.num) k r).Ready ∧
      (commonRow p Q.q m points.order.n table.labels (fun i e => (z i e).val.num) arms k r).Ready := by
  -- Allocate one unit across the n extraction rows and the low copies.
  -- The row table gives the least integer meeting the common condition.
  let c : ℚ := 1 / ((n:ℚ) + points.order.n)
  have N : points.order.n = Fintype.card ι := by
    rw [← Fintype.card_fin points.order.n]
    exact Fintype.card_congr points.order.enum
  have cp : (c:ℝ) = 1 / ((n:ℝ) + Fintype.card ι) := by simp [c,N]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have size : 0 < (n:ℝ) + Fintype.card ι :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hn) (Nat.cast_nonneg _)
  have unit : ((n:ℝ) + Fintype.card ι) * (c:ℝ) = 1 := by
    rw [cp,mul_one_div,div_self size.ne']
  let b := SmallBox.make table.labels z Q.q m hs
  have hz (j : Fin n) (e : L) : z j e ∈ b.W := SmallBox.covers table.labels z Q.q m hs j e
  have count : 0 < n + points.order.n := Nat.add_pos_left (NeZero.pos n) _
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr ((startAt_pos _ _ count).trans_le hk)
  have le := (startAt_le T marks.order.sensor H hH count k).mp hk
  rw [Nat.cast_add,N] at le
  have high : roof T / (k:ℝ) ≤ c := by
    rw [cp,le_div_iff₀ size,mul_comm,← mul_div_assoc,div_le_iff₀ pos,one_mul]
    exact le

  -- Use exactly the two local comparisons that yielded the ordinary bound.
  have row := Paired.row_lower w ρ i Q D d hq hs hd hm V lows z T table.labels
    hlows hc.used hc.valid hc.seen hw lo k pos
  have step := D.block w V (V ⊔ View.copy finalSite (fun e j => z j e)) (Fintype.card ι) T
    (ExactPrice.Offset.copied table z) (ExactPrice.Offset.copied_ok table z printed)
    marks H hH k pos table printed _ (Copies.entry_ok points n) c high row.2.1
  let a : Lane (𝓞 ℚ) L := ⟨T,b,fun e => ⟨z 0 e,hz 0 e⟩,finalSite,d,hc.used,hc.valid 0⟩
  let arg : Auxiliary.DataOf a := ⟨hc.slope,hc.order⟩
  have pay := Paired.credit a arg rfl (pairedAt Z w (ints i) ρ) w hc.H hc.height
    k pos c high row.2.2
  refine ⟨row.1.mono ?_,fun r => ⟨?_,?_⟩⟩
  · exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left high size.le).trans_eq unit)
  · have ok := step r
    rw [← N] at ok
    exact ok
  · have ok := pay r
    rw [← Secondary.congruent b.Z arms.get (Secondary.named arg hc.H) hc.len hc.agreed,
        smallReserve_eq table.labels z Q ρ hq hs hm hw] at ok
    exact ok

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
