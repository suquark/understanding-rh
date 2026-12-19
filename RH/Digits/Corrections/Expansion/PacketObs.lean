module
public import RH.Coefficients.FiniteCuts.Tables.Middle
public import RH.Digits.Recovery.High.Bank

public import RH.Digits.Corrections.Expansion.Statement
public import Mathlib.NumberTheory.NumberField.Basic
public import RH.Digits.Labels.ResidueRows

import RH.Digits.Arithmetic.Residue
import RH.Prices.Views.Basic

/-!
# Applying job results to seed packets

After bit decomposition and pad preparation, we have the inputs to all the jobs.
We explain, for one packet and one lane, how to use job results (one result per bit).
Scaling and summing over bits gives a packet correction with a tag-test guarantee
that **subtracting it zeroes out** the scaled packet in a neighborhood of horizontal
momentum 1. This uses not only job correctness, but also the bank property (a packet
vanishes outside its output sector and within the sector agrees with a product).

Job results will be obtained at some *later* state, so we allow for that already in
this file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open FiniteCuts Filter Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Packet correction contract. Here `w` is the original packet signal (in one lane)
and `z` the correction. -/
structure Correct (Q : DigitPrime K) {s : Scale Q.q sa} (d : Digit s) (B : ℕ)
    {E : Type} (V : View Plane E) {ι : Type} [Finite ι]
    (lows : ι → Low Q E) (w z : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (z e) (d.j * Q.c - B)
  peel : (V.withLows lows).Knows Q.q (Q.red (d.j + 1) ∘ z) (fun P => max (P 0) 0)
  tag : ∀ᶠ L in rowLists V (𝓞 K),
    onStrip s lows L (Q.step d.j • w - z)

/-- Inputs for a batch of jobs. -/
structure Batch (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) where
  sz : Size Q s C
  base : State
  bank : SeedBank K n base.E
  o : Sig n base.E (𝓞 K)
  valid : bank.Seen Q.q s.m C base.view o
  bits : Bits Q (sz.params valid.M_lower valid.M_upper) C s.b base.view n bank.x bank.Ux

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}

namespace Batch

variable (b : Batch Q s C n)

/-- Clock parameters. -/
abbrev p : Params := b.sz.params b.valid.M_lower b.valid.M_upper

/-- Starting state for all the jobs. -/
abbrev start : State where
  E := b.base.E × b.bits.Fresh
  view := b.base.view.prod b.bits.fresh

/-- Log width allowance for the scale of low letters. -/
abbrev η : ℝ := b.p.r * Q.c

/-- One job. -/
def job (a : b.bank.W) (j : Fin n) (k : b.bits.Bit) :
    Job b.p (Q.β b.p.r) b.start.E where
  Ix := b.bank.Ix (b.bank.key a)
  Iy := b.bank.Iy a
  Iw := b.bank.Iw a
  triple := b.valid.sectors a
  Ux := b.bank.Ux (b.bank.key a)
  Uy := b.bank.Uy a
  wx := b.valid.x_wall _
  wy := b.valid.y_wall _
  y := b.bank.y a j ∘ Prod.fst
  bit := b.bits.bit (b.bank.key a) j k
  pad := b.bits.pad (b.bank.key a) j k
  bit_idem e := by
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> simp [h]

section
variable (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)

private lemma job_low (i : Fin b.p.B) :
    (b.job a j k).low i = (b.bits.low (b.bank.key a, j, k, i)).x :=
  funext fun _ => (b.bits.low_x ..).symm

lemma held : (b.job a j k).Held b.start.view := by
  refine ⟨(b.valid.holds_y a j).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1), ?_⟩
  have hb := b.bits.bit_held (b.bank.key a) j k
  have hp := b.bits.pad_held (b.bank.key a) j k
  intro l
  cases l with
  | bit => exact hb
  | pad i => exact hp i
  | low i => exact hb.map₂ (hp i) (fun x y => _ * x + y)

lemma small : (b.job a j k).Small b.η := by
  have le : (b.p.B : ℝ) ^ 2 ≤ (b.p.B : ℝ) ^ 3 := by
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast (le_trans (by decide) b.p.q_lower).trans b.p.B_lower
  refine ⟨fun e => (b.valid.width_y a j _).mono b.sz.width_le, fun l e => ?_⟩
  cases l with
  | bit =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    change WidthLE (b.bits.bit (b.bank.key a) j k e) _
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> rw [h]
    · exact .zero
    · exact WidthLE.one.mono (by positivity)
  | pad i =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    exact (b.bits.pad_width (b.bank.key a) j k i e).mono le
  | low i =>
    simp only [Job.letter, Letter.cost, Nat.cast_one, one_mul]
    rw [job_low]
    exact (b.bits.low_width _ _).mono (add_le_add le le_rfl)

end

variable {T : State}

/-- Low signals pulled to a later stage. -/
abbrev lows (f : Hom b.start T) (k : Bits.Idx b.bank.X n b.bits.Bit b.p) : Low Q T.E :=
  (b.bits.low k).comap f

/-- Passing back to initial labels. -/
def back (f : Hom b.start T) : T.E → b.base.E :=
  Prod.fst ∘ f

lemma base_le (f : Hom b.start T) : b.base.view.comap (b.back f) ≤ T.center :=
  fun _ _ _ h => (f.map h).1.1

/-- Peel input: pads are available after reading lows. -/
private lemma pads (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T) (i : Fin b.p.B) :
    (T.view.withLows (b.lows f)).center.Holds
      !₂[b.p.V, 0] (((b.job a j k).comap f).pad i) := by
  have at_pad := b.bits.pad_at (b.bank.key a) j k i
  rw [← b.bits.withLows_eq] at at_pad
  rw [show !₂[b.p.V, 0] = b.p.V • axis by ext i; fin_cases i <;> simp]
  exact at_pad.holds.pull (f := f) (by
    simp only [View.center_withLows, View.comap_withLows]
    exact View.withLows_mono _ f.map)

/-- Multiplier that clears the γ denominator (and applies the digit-index scaling). -/
abbrev u (d : Digit s) : 𝓞 K := Q.quotPow d.j b.p.r b.p.d

/-- Take the job results `r`, linearly combine and scale by `u`. -/
def combine (d : Digit s) (r : b.bits.Bit → 𝓞 K) : 𝓞 K :=
  b.u d * ∑ k, b.bits.c k * r k

/-- Each summand uses its own correction, tag and low-letter certificate. -/
lemma correct_table
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K)
    (hr : ∀ k, ((b.job a j k).comap f).SuccessOn T.view b.η (fun e => r e k)) :
    Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) (b.combine d ∘ r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    refine WidthLE.mono ?_ (b.sz.width_packet b.valid.M_lower b.valid.M_upper d.j)
    refine (Q.width_quotPow _ _ _).mul (WidthLE.sum_of_card ?_ ?_)
    · exact fun k _ => (b.bits.c_width k).mul ((hr k).width e)
    · rw [Finset.card_univ]
      refine le_trans ?_ b.sz.bits_le_exp
      exact_mod_cast b.bits.card_le
  ·
    have each (k : b.bits.Bit) :
        (T.view.withLows (b.lows f)).Knows Q.q (fun e => Q.red (d.j + 1) (r e k))
          (fun P => max (P 0) 0) := by
      let : Fact (Nat.Prime b.p.q) := ⟨Q.prime_q⟩
      exact (hr k).peel (d.j + 1) (Q.red (d.j + 1)) _
        (View.center_mono (View.le_withLows ..)) (b.pads a j k f)
    let x (k : b.bits.Bit) (e : T.E) :=
      Q.red (d.j+1) (b.bits.c k) * Q.red (d.j+1) (r e k)
    have terms (k : b.bits.Bit) : (T.view.withLows (b.lows f)).Knows Q.q (x k)
        (fun P => max (P 0) 0) :=
      (each k).const_mul (Q.red (d.j+1) (b.bits.c k))
    have t := View.Knows.sum (s:=Finset.univ) (x:=x) (fun k _ => terms k)
    exact (t.const_mul (Q.red (d.j+1) (b.u d))).congr fun e => by
      simp [combine,x,Finset.sum_apply]
  · filter_upwards [listPull (b.back f) (b.base_le f) (b.valid.agree.and b.valid.localize),
      eventually_all.mpr fun k => (hr k).tag] with L av jobs
    obtain ⟨U,⟨agree,localize⟩,hU⟩ := av
    let J := fun k => (b.job a j k).comap f
    have ready (k : b.bits.Bit) :
        Nonempty (Recorded (J k) (fun e => r e k) Q (b.lows f) L s.core) := by
      obtain ⟨angles,ha,walls,expr,edge,hc,hx,hy,trace⟩ := jobs k
      refine ⟨⟨angles,ha,walls,edge,hx,hy,expr,hc,trace,
        (fun i => (b.bank.key a,j,k,i)),?_,?_⟩⟩
      · intro i
        exact congrArg (fun g => g ∘ f) (b.job_low a j k i).symm
      · intro x hx
        have hl := s.regL.subset (s.regL.core_subset hx)
        obtain ⟨i,hi⟩ := b.bits.cover x hl.1 hl.2
        refine ⟨i,?_⟩
        intro y lo up
        have wide : 4*b.p.b ≤ 8*b.p.b :=
          mul_le_mul_of_nonneg_right (by norm_num) (by unfold Params.b; positivity)
        obtain ⟨mem,gap⟩ := hi y lo (up.trans wide)
        refine ⟨interior_subset (mem _ _ _),?_⟩
        rw [lows,Low.v_comap,b.bits.low_v]
        exact lt_trans (by norm_num) gap
    have rep :
        (∑ k, b.bits.c k • ((J k).bit * (J k).y)) =
        (b.bank.x (b.bank.key a) j * b.bank.y a j) ∘ b.back f := by
      funext e
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
      simp_rw [← mul_assoc]
      change (∑ k, b.bits.c k * b.bits.bit (b.bank.key a) j k (f e) * b.bank.y a j (b.back f e)) =
        b.bank.x (b.bank.key a) j (b.back f e) * b.bank.y a j (b.back f e)
      rw [← Finset.sum_mul, b.bits.rep]
      rfl
    have agree' :
        FromRows L ((b.bank.w a j ∘ b.back f) - ∑ k, b.bits.c k • ((J k).bit * (J k).y))
          (within (b.bank.Iw a))ᶜ := by
      rw [rep]
      exact (agree a j).pull hU
    let c : PieceData Q b.p (b.lows f) L s.core b.bits.Bit :=
      ⟨b.bank.w a j ∘ b.back f, Q.step d.j, b.u d,
       Q.quotPow_mul (b.sz.depth_le _ _ d hd), {P | (b.bank.Iw a).interior P},
       b.bits.c,J,fun _ => rfl,fun k e => r e k,ready,
       agree',(localize a j).pull hU⟩
    rw [show b.combine d ∘ r = b.u d • ∑ k, b.bits.c k • (fun e => r e k)
      from funext fun e => by simp [combine]]
    intro _ _ S v ℓ ρ depth hv mem
    exact c.strip (s:=s) rfl S v ℓ ρ depth hv mem

end Batch

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
