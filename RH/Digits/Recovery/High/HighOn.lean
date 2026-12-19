module
public import RH.Digits.Comparison.FrameExistence
public import RH.Digits.Labels.MaskConvexity
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Mask
public import RH.Digits.Labels.Read
public import RH.Digits.Comparison.Aperture
public import RH.Digits.Comparison.DigitIndex
public import RH.Digits.Recovery.Circuits.Defs
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.High.Bank
public import RH.Digits.Recovery.Lower.Bank
public import RH.Digits.Recovery.High.TwoSeeds
import all RH.Digits.Recovery.High.Extract
public import RH.Digits.Recovery.High.TurnPackets
public import RH.Digits.Recovery.Circuits.Realization
import RH.Digits.Recovery.Circuits.Square
import RH.Digits.Recovery.Circuits.CircuitMap
import RH.Digits.Arithmetic.Width
import RH.Digits.Recovery.Splitting.Binary
import all RH.Digits.Recovery.Lower.Localize
import all RH.Digits.Recovery.Lower.Extract
import all RH.Digits.Recovery.Circuits.Digits

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Birth NumberField Primes OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K]
section
variable {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}
open Extract

open Fan.PulseCode SeedBank

/-- There is a raw seed bank for the leading output of the last multiplication. -/
theorem Fork.Final.seedOn [IntegralChart K]
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    {b : ℕ} (er : (b:ℝ) = p.B) (surface : ExactSites.Surface s.walls)
    {R : Type} (u : E ≃ R) (ctrl : R → Equiv.Perm (Fin n))
    (v : R → Report p.count n Pairs) (hc : ∀ e, ctrl (u e) = s.ctrl e)
    (hv' : ∀ e, v (u e) = report f e) :
    ∃ bank : SeedBank K n E, bank.SeenRaw q m C V (lead (f.raw s.ctrl p.k)) ∧
      bank.M = p.B ^ 210 ∧ (Fintype.card bank.X : ℝ) ≤ p.B ^ 2000 ∧
      (∀ i j e, WidthLE (bank.x i j e) H) ∧
      ∃ (x : Factors b p.count ≃ bank.X) (w : Products b p.count p.k ≃ bank.W),
        (entries b p.k ctrl v).Links bank u x w := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  -- True = permuted branch, false = subtracted branch.
  let g : Bool → Branch p n E (𝓞 K) := fun b ↦ cond b F.fst (flipY F.snd)
  let π : Bool → E → Equiv.Perm (Fin n) := fun b ↦ cond b s.ctrl 1
  let B := Observed.packed s.walls b g π (ExactSites.keyOrder er) (ExactSites.packetOrder er)
  have ok : B.SeenRaw q m C V (F.raw s.ctrl p.k) ∧
      B.M = p.B ^ 210 ∧ (@Fintype.card B.X B.fintypeX : ℝ) ≤ p.B ^ 2000 ∧
      ∀ i j e, WidthLE (B.x i j e) H := by
    refine Observed.of_packets hk hsize s.walls er surface g π ?_ ?_ ?_ ?_ ?_ hwidth ?_ ?_ ?_
    · rintro (_|_) i
      · exact (hv.snd.held_x i).mono le_sup_right
      · exact (hv.fst.held_x i).mono le_sup_right
    · rintro (_|_) i
      · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
      · exact (hv.fst.held_y i).mono le_sup_right
    · rintro (_|_) i j l
      · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
      · exact (hv.fst.held_w i j l).mono le_sup_right
    · rintro (_|_)
      · exact fun z _ ↦ V.center.holds_const z 1
      · exact s.hctrl
    · rintro (_|_) i j hi hj
      · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
        rw [Finset.sum_neg_distrib, hv.snd.sum_w i j hi hj, mul_neg]
        rfl
      · exact hv.fst.sum_w _ _ hi hj
    · rintro (_|_) i j e
      · exact (hsnd.1 i j e).1
      · exact (hfst.1 i j e).1
    · rintro (_|_) i j e
      · exact (hsnd.2 i j e).1.neg.mono hwidth
      · exact (hfst.2 i j e).1.mono hwidth
    · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
      exact congrArg (_ + ·) (flipY_out F.snd).symm
  let kx : Factors b p.count ≃ Keys p := Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.subtypeEquivRight fun i => decide_eq_true_iff.trans (ExactSites.left_bins er i))
  let kw : Products b p.count p.k ≃ Bool × Triples p := Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.subtypeEquivRight fun i =>
      decide_eq_true_iff.trans (ExactSites.triples_spec er p.k_ge le_rfl i))
  refine ⟨B,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,kx,kw,?_⟩
  refine ⟨fun _ => rfl,?_,?_,?_,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨s,i⟩ l e
    dsimp only [entries]
    rw [hv']
    cases s <;> rfl
  · rintro ⟨s,i⟩ l e
    dsimp only [entries]
    rw [hv']
    cases s
    · exact (map_neg (chartIntegral K) _).symm
    · rfl
  · rintro ⟨s,i⟩ l e
    dsimp only [entries]
    rw [hv']
    cases s
    · exact (map_neg (chartIntegral K) _).symm
    · rfl
  · rintro ⟨s,i⟩ e
    dsimp only [entries]
    rw [hc]
    cases s <;> rfl

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
