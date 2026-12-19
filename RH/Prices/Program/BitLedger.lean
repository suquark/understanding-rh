module
public import RH.Prices.Derivation.OpenData
public import RH.Prices.Program.IntegralMass
import Mathlib.Data.Nat.Log

/-! Quote the precision of every finite correction directly in bits.
A positive ledger bounds the sum of the precisions. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Arith Tensor Schanuel TensorHeight NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis HeightCount
open scoped Classical
namespace Certified.FiniteInput


def archBits (s n : ℕ) := Nat.log 4 (s^n)

variable {K : Type} [Field K] [NumberField K] [Rows K]

def levels (k : Row K → ℕ) (a M : ℕ) : Places K → ℤ :=
  Sum.elim (fun v => (M:ℤ)+2-k v) (fun _ => (M:ℤ)+2+a)

omit [NumberField K] in
lemma room {D J B n : ℕ} (hj : 0 < J)
    (h : threshold D B J ((Rows.places (K:=K)).card + 1) J ≤ n) :
    fee D B J ≤ n ∧
      (fee D B J+3)*((Rows.places (K:=K)).card + 1) ≤ n/J := by
  constructor
  · refine le_trans ?_ h
    exact ((Nat.le_add_right _ 3).trans (Nat.le_mul_of_pos_right _ hj)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · apply (Nat.le_div_iff_mul_le hj).2
    rw [Nat.mul_right_comm]
    exact h

omit [NumberField K] in
lemma by_bits (k : Row K → ℕ) {n J M a : ℕ}
    (space : (M+3)*((Rows.places (K:=K)).card + 1) ≤ n/J)
    (pos : 0 < ledger (levels k a M)) :
    (∑ v, k v) < a+n/J := by
  have degree (v : FinPlace K) : v.deg = 1 := rfl
  have eq : ledger (levels k a M) =
      ((a:ℤ) + ((M:ℤ)+3) * ((Rows.places (K:=K)).card+1)) - (∑ v, (k v:ℤ)) := by
    simp only [ledger,levels,Sum.elim_inl,Sum.elim_inr,degree,Nat.cast_one,one_mul,
      sub_add_eq_add_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Row,Fintype.card_coe]
    ring
  rw [eq] at pos
  exact lt_of_lt_of_le (by exact_mod_cast sub_pos.mp pos : (∑ v, k v) <
    a+(M+3)*((Rows.places (K:=K)).card+1)) (Nat.add_le_add_left space _)

variable {X : Type} [Fintype X]

omit [Rows K] [NumberField K] in
lemma arch_open {T : X → K} (z : X → ℤ) (eq : ∀ x, T x = z x)
    (n : ℕ) (σ : K →+* ℂ) :
    ∑ i, ‖σ (tpow T n i)‖^2 < ((2:ℝ)^(archBits (Charges.mass z) n+1)) ^ (2:ℕ) := by
  have sq : ∑ i, ‖σ (tpow T n i)‖^2 = (↑(Charges.mass z):ℝ)^n := by
    have h := congrArg (fun x : ℝ => x^2)
      ((Price.archEu_tpow (.mk σ) T n).trans (congrArg (· ^ n) (Charges.arch_mass z eq (.mk σ))))
    rw [Price.archEu, finsum_eq_sum_of_fintype, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      pow_right_comm, Real.sq_sqrt (by positivity)] at h
    exact h
  rw [sq,pow_right_comm (2:ℝ), show (2:ℝ)^2 = 4 by norm_num]
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) (Charges.mass z ^ n)

lemma ready {T : X → K} (z : X → ℤ) (eq : ∀ x, T x = z x)
    (k : Row K → ℕ) {B n : ℕ} (M : ℕ)
    (cap : ∀ v, k v ≤ n*B)
    (e : Row K → (Fin n → X) → K)
    (depth : ∀ v x, v.val.abv (e v x) < (2:ℝ)^((1:ℤ)-k v)) :
    Clears (levels k (archBits (Charges.mass z) n) M) M (n*B) (tpow T n) e := by
  intro t
  cases t with
  | inl v =>
    constructor
    · intro x
      simp only [read,levels,Sum.elim_inl,errors]
      push_cast
      rw [show (M:ℤ)+2-k v-1-M = 1-k v by omega]
      exact depth v x
    · intro x
      simp only [read,levels,Sum.elim_inl,errors,Pi.sub_apply]
      push_cast
      rw [sub_eq_add_neg]
      refine (v.val.isNonarchimedean _ _).trans_lt (max_lt ?_ ?_)
      · refine (IntegerEntry.power z eq x).bounded v.val.isNonarchimedean |>.trans_lt ?_
        apply one_lt_zpow₀ (by norm_num : (1:ℝ)<2)
        have := cap v
        omega
      · have := cap v
        rw [map_neg_eq_map]
        exact (depth v x).trans_le (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
  | inr =>
    simp only [Open,errors,read,levels,Sum.elim_inr,sub_self,Pi.zero_apply,map_zero,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero]
    push_cast
    constructor
    · let a := archBits (Charges.mass z) n
      rw [show (M:ℤ)+2+a-1-M = ↑(a+1:ℕ) by omega,zpow_natCast]
      exact arch_open z eq n (Rows.arch K)
    · positivity

end Certified.FiniteInput
