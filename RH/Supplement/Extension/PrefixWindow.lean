import RH.Supplement.Extension.PrefixScale

/-! The physical instance never evaluates the real c, t, or c/t. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitSum High Primes
open High.History ExactPrice.Offset
open ExactPrice.Temperatures
namespace ResidueGrowth.Ordinary.Request

variable {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (idx : Grid.Cases j A)
    (step : ℕ)

def generate {L X I : Type} (raw : SectorSchema.Raw L X I)
    (ws : List (Σ _ : ℕ, Graded.Deg X I)) (es : List ExactPrice.Payments.Line) (r : ℕ) :=
  let floor := batchFloor raw ws
  let k := sampleLevel hj ha idx step floor
  let pool := SlopeStep.pool (history hj ha idx) (base j A)
  sectorRow hj ha idx step floor raw pool k es r

theorem generate_ok {L X I : Type} (raw : SectorSchema.Raw L X I)
    (ws : List (Σ _ : ℕ, Graded.Deg X I)) (es : List ExactPrice.Payments.Line) (r : ℕ) :
    ∃ l f, generate hj ha idx step raw ws es r = some (l,.high f,true) :=
  success ..

def blockScale (batch : Block) (past : Hist) :=
  SlopeStep.factor (history hj ha idx) (length j A)
    (SlopeStep.batchAsk (history hj ha idx) 1000003 (base j A) (length j A) A
      (copies j A) (lowWidth (base j A) (length j A) (100*digitExponent+3))
      (1/(16000*A)) batch.length past.length)

/-- A single paid row of a nonempty block gives both hypotheses on
the stride in `supplied`. Only the integer `blockScale` is used at run time. -/
theorem certified_stride (batch : Block) (past : Hist)
    {P gain height d u : ℝ} {row : Batch}
    (good : (history hj ha idx).good)
    (used : row ∈ (history hj ha idx).hist.flatten)
    (top : row.scale ≤ P)
    (hh : 0 ≤ height) (hg : 0 < gain)
    {a : Gain.Table d u}
    (paid : Gain.Certified (fun p => p ∈ SlopeStep.pool (history hj ha idx) (base j A))
      (height + gain) a)
    (order : ∀ p, a.order p ≤ length j A) :
    let book := history hj ha idx
    let q := SlopeStep.batchAsk book 1000003 (base j A) (length j A) A
      (copies j A) (lowWidth (base j A) (length j A) (100*digitExponent+3))
      (1/(16000*A)) batch.length past.length
    let c := Gain.stride P (SlopeStep.pool book (base j A)).card (gain/2) q
    0 < c ∧ c⁻¹ ≤ (blockScale hj ha idx batch past : ℝ) := by
  intro book q c
  have hp := row.scale_pos.trans_le top
  have floor : (SlopeStep.cap book:ℝ)⁻¹ ≤ P := by
    refine le_trans ?_ top
    have inv := (SlopeStep.scale_control good used).2
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr row.scale_pos) inv
  have total := SlopeStep.income paid order hh
  have mass : 0 < ((SlopeStep.pool book (base j A)).card:ℝ) := by
    by_contra! h
    exact hg.not_ge (total.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h))
  exact ⟨Gain.stride_pos hp mass (half_pos hg) q,
    SlopeStep.bounded q hp mass (half_pos hg) floor ((half_le_self hg.le).trans total)⟩

variable (batch : Block) (past : Hist)
    (occurs : List.IsSuffix (batch :: past) (history hj ha idx).hist)

include occurs in
theorem scale_ok (floor : ℕ) {c t : ℝ}
    (lim : c⁻¹ ≤ (blockScale hj ha idx batch past : ℝ))
    (ht : 0 < t) (hz : t ≤ heat hj ha idx step) :
    (c/t)⁻¹ ≤ (sampleLevel hj ha idx step floor:ℝ) :=
  (PageOrder.sufficient (history hj ha idx) 1000003 (base j A) (length j A) A
    (100*digitExponent+3) (copies j A) batch past occurs (heat hj ha idx step)
    (pair hj ha idx step floor).1 lim ht hz).2

open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly ExactPrice.Residue
open Activation DigitLabels NumberField
open ExactPrice.Payments.IssuedLevel

variable {L : Type} [Fintype L] {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (i : ℚ →+* K) (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    (D : Data L) (hD : Shows D.cols V.center) (u : Roster S)
    (ws : List (Roster.Index S)) (es : List Payments.Line) (r : ℕ)

include hD occurs in
theorem supplied {c t : ℝ} (hc : 0 < c)
    (lim : c⁻¹ ≤ (blockScale hj ha idx batch past : ℝ))
    (ht : 0 < t) (hz : t ≤ heat hj ha idx step) :
    let a := u.raw D
    let s₀ := SlopeStep.pool (history hj ha idx) (base j A)
    let floor := batchFloor a ws
    let k := sampleLevel hj ha idx step floor
    let n := max r k
    let N := sectorFloor hj ha idx step floor a s₀ k es r
    ∃ l f, generate hj ha idx step a ws es r = some (l,.high f,true) ∧
    let row := response (Certificate.decodeAt (Probe.iso K) (prefixAt N) l)
    ∀ b : (pricedSectors i V S t).LiveTest, b.val ∈ ws →
      Pullback.Batch.OnColumn i V S s₀ t n row (c/t) b := by
  intro a s₀ floor k n N
  obtain ⟨l,f,ok⟩ := success hj ha idx step floor a s₀ k es r
  refine ⟨l,f,ok,?_⟩
  intro row b hb
  have hk := scale_ok hj ha idx step batch past occurs floor lim ht hz
  exact read_sectors hj ha idx step floor s₀ k es r i V S t D hD u N le_rfl ok (c/t)
    (div_pos hc ht) hk b (covers_degrees hj ha idx step a ws b.val hb)

end ResidueGrowth.Ordinary.Request
