module
public import RH.Digits.Corrections.Evaluate.ClockScale
public import RH.Digits.Recovery.Signals.CircuitDeck
public import RH.Digits.Corrections.Expansion.PacketObs
public import RH.Digits.Recovery.Circuits.Square

/-! Every triple of packet, lane and bit is visited once. The width
budget already includes this entire product. No comparison of the
columns, lookup of an earlier occurrence or zero test is needed. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch
open Fan.IntegerPad Birth Resonance Primes NumberField DigitLabels
open OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
  {C n : ℕ} (b : Batch Q s C n) {U : ℕ} (hU : widthCoordCost K ≤ U)
  (field : (Fan.fieldCut K U : ℝ) ≤ Realization.Q b.p)

def axes (a : b.bank.W) : Arithmetic.Angles :=
  ⟨b.bank.rightQ (b.bank.key a),b.bank.yLoQ a,b.bank.wLoQ a,b.bank.wHiQ a⟩

abbrev Entry := b.bank.W × Fin n × b.bits.Bit

def sensor (x : b.start.E) (i : b.Entry) : (Letter b.p.B → ℤ) × ℤ :=
  let j := b.job i.1 i.2.1 i.2.2
  Arithmetic.starts (S:=b.start) j.letter j.y x

def good (i : b.Entry) (T : State) (f : Hom b.start T) (z : T.E → 𝓞 K) :=
  ((b.job i.1 i.2.1 i.2.2).comap f).SuccessOn T.view b.η z

include hU field in
theorem one_entry (i : b.Entry) (T : State) (f : Hom b.start T)
    (e : Arithmetic.Tree b.p.B b.p.k) (he : Arithmetic.Correct b.p e) :
    Pass.Exec (Arithmetic.compute Q.q (b.axes i.1) e) (fun x => b.sensor (f x) i)
      (chartIntegral K) b.p.tol (fun U g => b.good i U (f.trans g)) := by
  let j := b.job i.1 i.2.1 i.2.2
  have ok : (b.axes i.1).Exact (j.comap f).toPitch.frame :=
    ⟨(b.valid.slope_exact _).2,(b.valid.y_exact _).1,(b.valid.w_exact _).1,(b.valid.w_exact _).2⟩
  have hη : 0 ≤ b.η := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
  have run := Arithmetic.compute_ok hU field (S:=T) (j.comap f) ok e he hη b.bits.eta_le
    ((b.held ..).comap f f.map) ((b.small ..).comap f)
  rw [show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at run
  exact run

omit [IntegralChart K] in
theorem full_budget (d : Digit s) : (∑ _ : b.Entry, b.p.tol) ≤ n * (1 / d.R) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold Entry
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
    mul_assoc, mul_assoc]
  exact b.sz.total_error _ _ d n _ _ b.valid.card_W b.bits.card_le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch
end
