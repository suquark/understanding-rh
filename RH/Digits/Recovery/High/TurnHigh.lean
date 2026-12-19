module
public import RH.Bounds.Cold.PairedPay
public import RH.Digits.Recovery.High.TurnDelivery
import all RH.Digits.Recovery.Signals.PulseAt
public import RH.Digits.Recovery.Low.LowOn
public import RH.Digits.Recovery.High.HighOn
import all RH.Digits.Recovery.Depth.Low
import all RH.Digits.Recovery.Circuits.Pulse
import all RH.Digits.Recovery.Circuits.Digits
import RH.Digits.Arithmetic.Width
import RH.Digits.Arithmetic.Residue
import RH.Digits.Comparison.Charge
import RH.Digits.Recovery.Circuits.Square
import RH.Digits.Recovery.Circuits.CircuitOps
import RH.Tactics.Pulse
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Recovery.Splitting.Tree
import RH.Digits.Recovery.Splitting.Wall
import RH.Digits.Recovery.Splitting.Basic
import RH.Geometry.Width.Cell
import RH.Digits.Arithmetic.Defs
import RH.Digits.Labels.Holds
import RH.Digits.Recovery.Circuits.Defs
import RH.Digits.Recovery.Splitting.Binary

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Primes Reflection.Mirror Birth NumberField OAI.NumberTheory.Transcendence.Tensor
open Certified Certified.Watch PriceDescent.Window Filter
variable {K : Type} [Field K] [NumberField K]
    {F : Type} [Field F] (Z : Kit F)
variable {Ω : Type*} {G : Filter Ω}

variable [IntegralChart K]

theorem Realization.high_sheet {Q : DigitPrime K} {J : Ice G (ZMod Q.q)}
    (price : PriceAt Q J) {sa : ScaleParams} {U V : ℕ} (hU : widthCoordCost K ≤ U)
    {s : Scale Q.q sa} {d : Digit s} (hL : (pulseCut K Q.q U V:ℝ) ≤ d.R) (hd : ¬ d.low)
    {n b : ℕ} (hn : 0 < n) {p : Params Q.q} (h : Tuned Q p d)
    (r : Realization Q p n) (surface : ExactSites.Surface r.setup.walls)
    (eb : (b:ℚ) = d.sizeQ) (program : Fan.PulseCode.coded b r) :
    ∃ (T : State) (o : Sig n T.E (𝓞 K)),
      PairSeedOn Q (exponent+2) d T.view o J ∧
      Direct.WindowCost.extraCost Z J T.view (n*(3/d.R)) ∧
      ∃ bank : SeedBank K n T.E, bank.M = d.R^210 ∧
        bank.Seen Q.q s.m (exponent+2) T.view o ∧
        (SeedBank.high Q.q b p.count n p.k s.m (DigitSum.NumericPulse.seed Q n)).receipt
          T.view o bank := by
  have er : (d.sizeQ : ℝ) = p.B := d.cast_size.trans h.B.symm
  have en := (Rat.cast_natCast b).symm.trans ((congrArg Rat.cast eb).trans er)
  let S : State := r.T
  let a := DigitSum.NumericPulse.seed Q n
  let y := Fan.PulseCode.plan b p.count n p.k (Initial.rows Q.q n b) a
  obtain ⟨u,view,old,vals⟩ := program.run en a (fun _ => rfl)
  have ctrl (e : S.E) : (Initial.index ∘ y.old) (u e) = r.setup.ctrl e := by
    change Initial.index (y.old (u e)) = _
    rw [show y.old (u e) = r.f e from old e, r.ctrl]
    rfl
  obtain ⟨bank,hbank,hM,hcard,hx,ix,iw,source⟩ := r.final.seedOn r.narrow_fst r.narrow_snd
    (h.raw_bank_width hd) (h.k_high hd) h.raw_size en surface u (Initial.index ∘ y.old) y.value ctrl vals
  let B := SeedBank.splitZ s.m (p.B ^ 210)
  obtain ⟨hl,hB,hw,hc,herr⟩ := cutSettings (V:=V) (U:=U) hL h hd
  have hq' : 1 ≤ (Q.q : ℝ) := by exact_mod_cast Q.prime_q.one_lt.le
  have hB' := (Nat.cast_le.mpr (Fan.fieldCut_lower K U)).trans hB
  let Mq := (b:ℚ)^210
  let Bq : ℚ := ((s.m:ℚ) * Mq)^60
  have hBQ : (Bq:ℝ) = B := by
    unfold Bq Mq
    push_cast
    rw [en]
  have hMQ : (Mq:ℝ) = bank.M := by unfold Mq; push_cast; rw [en,hM]
  obtain ⟨T, f, hf, bank', hM', hb', out⟩ :=
    SeedBank.send (S:=S) _ y.data u ix iw source view hbank hq' s.m_pos hl
      (Fan.pads_keyed K hU B hB ⟨Bq,hBQ⟩) hB' (by rw [hM]) (by positivity) hw hx hc hBQ hMQ
  have he : n * (2 / d.R) + n * ((Fintype.card bank.X : ℝ) * (1 / B^160)) ≤
      n * (3 / d.R) := by
    have h0 : 0 ≤ B := by change (10000:ℕ) ≤ (B : ℝ) at hB'; linarith
    have hstep := (mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1 / B^160 from
      div_nonneg (by norm_num) (pow_nonneg h0 _))).trans herr
    rw [← mul_add, show (3:ℝ)/d.R = 2/d.R + 1/d.R by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hstep) (Nat.cast_nonneg _)
  have cap : bank'.M = d.R^210 := by rw [hM',hM,h.B]
  refine ⟨T, (fun i ↦ r.o i ∘ f), ?_, ?_, bank',cap,hb',out⟩
  case refine_2 =>
    refine ((Direct.WindowCost.pulse_price Z J h r).follow (Direct.WindowCost.cuts Z J hf.path)).mono ?_
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) d.R_pos.le)
      (Nat.cast_nonneg n)) le_rfl) he
  refine ⟨out.listed, ?_, ?_, bank',cap,hb'⟩
  · intro paid
    have good := price hn ∅ paid h r
    simp only [Realization.star_empty, Initial.toll_empty, mul_zero, add_zero] at good
    have out := Ice.balance_extend (o:=r.o) (Q:=Q) (J:=J) (d:=d) (a:=n * (2 / d.R))
      hf ⊥ 0 (by simpa only [sup_bot_eq,add_zero] using good)
    simpa only [View.comap_bot,sup_bot_eq,add_zero] using Ice.balance_mono out he
  · intro i e
    exact ((r.narrow i (f e)).1.mono (h.raw_width hd)).mono (pow_le_pow_right₀ d.one_le_log_R (Nat.le_add_right ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
