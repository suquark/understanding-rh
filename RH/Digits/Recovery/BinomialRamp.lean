import RH.Digits.Recovery.BinomialBatch
import RH.Bounds.PrimePowers.Sensors.RampTicketShape

/-! Use the actual long sensor of RampTicket. All outputs share the
same cut, end of the scan, and extra intercept b = σ / 64. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical RealInnerProductSpace
open RampTicket RampBand

namespace UniformDigits.BinomialRead

def outputPower (σ : ℝ) : Pair := ⟨(1/4:ℝ) • axis,-(σ/64)⟩

lemma ramp_room (J q : ℕ) {ρ : ℝ} (hr : 0 < ρ) (w H : ℕ) :
    0 ≤ (roof J q hr w H).head () (seed H) ∧
    seed H/64 < (roof J q hr w H).row (seed H) := by
  have p := (shape w H).room
  change 32 * cut w H ≤ seed H at p
  have s := seed_pos H
  change 0 ≤ 1/4*seed H + (-cut w H) ∧
    seed H/64 < (1/4-2/tolerance J q ρ)*seed H +
      (2/tolerance J q ρ * seed H - cut w H)
  constructor <;> linarith only [s,p]

lemma ramp_fit (J q : ℕ) {ρ : ℝ} (hr : 0 < ρ) (w H : ℕ) {j : ℕ} (hj : j ≤ w) :
    (outputPower (seed H)).b ≤ (scaled ((roof J q hr w H).head ()).pair (2^j)).b := by
  have hc : ((2^j:ℕ):ℝ) * cut w H ≤ seed H/64 := by
    rw [cut,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    norm_num
    have s := seed_pos H
    field_simp
    exact pow_le_pow_right₀ (by norm_num) hj
  change -(seed H/64) ≤ ((2^j:ℕ):ℝ) * -cut w H
  rw [mul_neg]
  exact neg_le_neg hc

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
  {L α : Type} [Fintype L] [Fintype α] (V : View Plane L) (S A : Sensors (𝓞 ℚ) L)
  {n : ℕ} (y : Fin n → L → ℤ) (M : α → Mask) (z : α → L → ℤ) (j : α → ℕ)

/-- Check only the auxiliary rows and the output row assigned to each
index. In particular one input sensor may supply many masks. -/
def Fits (w H : ℕ) : Prop :=
  ∀ l,
    ((∃ d : S.I, ∃ a : (S.tent d).I,
       S.z d = (fun e => (z l e:𝓞 ℚ)) ∧ V.center.Holds (S.tent d).row.pair.site (z l) ∧
       0 ≤ (S.tent d).row.b ∧
       FitsWire (M l) (scaled ((S.tent d).head a).pair (2^(j l))) (S.tent d).row.pair) ∨
     (∃ r, z l = y r ∧ j l ≤ w ∧ SingleWire (M l) (outputPower (seed H)) ⟨0,seed H/64⟩))

theorem ramp (J q : ℕ) {ρ : ℝ} (hr : 0 < ρ) (w H : ℕ) {t : ℝ} (ht : 0 < t)
    (ok : Fits V S y M z j w H) :
    Costs (plus Z) (rate (ints i) V M (letters (𝓞 ℚ) z j) t)
      (point i V (S ++ (A ++ stage J q (fun l e => (y l e : 𝓞 ℚ)) hr w H)) t) ((n:ℝ)/64) := by
  let C := stage J q (fun l e => (y l e : 𝓞 ℚ)) hr w H
  let U := S ++ (A ++ C)
  let out : Fin n → U.I := fun r => Sum.inr (Sum.inr r)
  refine paid V U out Z i M z j ht (seed_pos H) y (fun _ => ())
    (fun _ => rfl) (fun _ => (ramp_room J q hr w H).1)
      (fun _ => (ramp_room J q hr w H).2) ?_
  intro l
  rcases ok l with h|h
  · obtain ⟨d,a,hz,loc,pos,f⟩ := h
    exact use_aux V U out _ (Sum.inl d) a (z l) (2^(j l)) hz loc pos (M l) f
  · obtain ⟨r,hz,hj,f⟩ := h
    rw [hz]
    exact use_output V U out _ r () (y r) (2^(j l)) rfl
      (div_nonneg (seed_pos H).le (by norm_num)) (M l) ⟨_,ramp_fit J q hr w H hj,f⟩

end UniformDigits.BinomialRead
end
