module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.OpenData
public import RH.Prices.Program.IntegralMass
import Mathlib.Data.Nat.Log

/-! Use one bound per finite prime and one for the ordinary sum.
A positive ledger bounds the sum of the precisions. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Arith Tensor Schanuel TensorHeight NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis HeightCount
open scoped Classical
namespace Certified.FiniteInput

def archBits (s n : ℕ) := Nat.log 2 (s^n)

variable {K : Type} [Field K] [NumberField K] [Rows K]

def levels (k : Row K → ℕ) (a M : ℕ) : Places K → ℤ :=
  Sum.elim (fun v => (M:ℤ)+2-k v) (fun _ => (M:ℤ)+2+a)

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
    ∑ i, ‖σ (tpow T n i)‖ < (2:ℝ)^(archBits (Charges.mass z) n+1) := by
  have mult : ∑ i, ‖σ (tpow T n i)‖ = (↑(Charges.mass z):ℝ)^n := by
    simp only [tpow, tpi, map_prod, norm_prod]
    rw [← Fintype.prod_sum (ι := Fin n) (κ := fun _ => X)
      (f := fun _ x => ‖σ (T x)‖)]
    simp [Charges.mass, finsum_eq_sum_of_fintype, eq]
  rw [mult]
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Charges.mass z ^ n)

end Certified.FiniteInput
