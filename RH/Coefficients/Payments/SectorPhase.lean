module
public import RH.Coefficients.Score.Demand
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
variable {Ω : Type*} {G : Filter Ω} {R K L X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}

open Score PowerSeries
namespace Comparison
variable (J : Comparison G D t L) {U : J.Space X} {a : ℝ} {x : Signal R L X}
variable [CharZero K] [hp : Fact p.Prime]

lemma times_p (hx : payable D J.P t U.ρ a x) :
    payable D J.P t U.ρ (D.amount+a) ((p : Signal R L X) * x) := by
  intro l d
  rw [map_mul,map_natCast,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul K,map_smul,smul_eq_mul,map_mul]
  refine (mul_le_mul_of_nonneg_left (hx l d) (J.P.nonneg _)).trans_eq ?_
  have pos : 0 < J.P p := J.P.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  conv_lhs => lhs; rw [←Real.exp_log pos,J.scalar.hot]
  rw [← Real.exp_add,LocalData.amount]; congr 1; ring

lemma atom_paid {q : Bool} (hx : x.Vanishes) (hw : payable D J.P t U.ρ a x)
    (ha : D.balance 0 q ≤ a) : J.Integral U (D.atom q x) := by
  intro l
  refine (hw l).subst J.scalar.ultra (D.hasSubst_image hx _) (s:=D.basis q) fun j => ?_
  rcases (J.P.nonneg (PowerSeries.coeff j (D.basis q))).eq_or_lt with hh | hh
  · rw [←hh]; exact (exp_pos _).le
  apply (Real.log_le_iff_le_exp hh).mp
  refine (J.scalar.rate q 0 j).trans ?_
  simp only [Nat.cast_zero,zero_mul,zero_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha J.scalar.pos.le) (Nat.cast_nonneg j)

/-- Every ordinary p-divisibility on the original rows pays for n ≤ p. -/
lemma phase_by_budget {q : Bool} {n : ℕ} (hn : n ≤ p) (hx : x.Vanishes)
    (hw : payable D J.P t U.ρ (D.balance n q) x) :
    J.Integral U (D.atom q ((p : Signal R L X) * x)) := by
  refine J.atom_paid (hx.mul_left _) (J.times_p (U:=U) hw) ?_
  have lim := gain_bounded J.scalar.lt_one hn
  rw [Score.gain,J.scalar.hot_unit] at lim
  have h : n * D.beta / t ≤ D.amount / t := by
    refine le_trans (le_of_eq ?_) lim
    rw [LocalData.beta,LocalData.amount]; ring
  cases q <;> simp only [LocalData.balance_false, LocalData.balance_true, LocalData.owe, Nat.cast_zero] <;> linarith [(div_le_div_iff_of_pos_right J.scalar.pos).mp h]

lemma integral_phase_frob (hx : x.Vanishes) (hw : payable D J.P t U.ρ (D.owe 1) x) :
    J.Integral U (D.atom false x * D.atom true (x ^ p)) := by
  intro l
  have h := D.hasSubst_image hx l
  have ha' := (hw l).subst J.scalar.ultra h (s:=PowerSeries.subst
      ((PowerSeries.X:PowerSeries K) + (p:K)⁻¹ • PowerSeries.X^p) (PowerSeries.exp K))
    (fun j => by rw [← J.scalar.hot_owe]; exact Score.dwork J.scalar.ultra J.scalar.lt_one j)
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' _) h, subst_add h,
    subst_smul h, subst_pow h, subst_X h] at ha'
  · rw [Pi.mul_apply,D.atom_apply,show D.basis false = PowerSeries.exp K from rfl,
       D.atom_at true (hx.pow hp.out.ne_zero),ite_eq_left rfl,
       ← subst_exp_add h ((D.hasSubst_image (hx.pow hp.out.ne_zero) _).smul' _), map_pow]
    exact ha'
  · simp [PowerSeries.smul_eq_C_mul,hp.out.ne_zero]

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
