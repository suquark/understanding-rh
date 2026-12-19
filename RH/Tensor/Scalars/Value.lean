module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Scalars.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Finite prices on a rational field. Unit tests use only divisibility of integers. -/

@[expose] public section
noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

section
variable {F : Type*} [Field F] [NumberField F] (u : FinPlace F)

lemma abv_eq_step {x : F} (hx : x ≠ 0) :
    u.abv x = u.step ^ log (u.reading x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_eq_step_zpow_iff (x : F) (n : ℤ) :
    u.abv x = u.step ^ n ↔ u.reading x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, u.valToReal_strictMono.injective.eq_iff]

lemma abv_le_step_zpow_iff (x : F) (n : ℤ) :
    u.abv x ≤ u.step ^ n ↔ u.reading x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, u.valToReal_strictMono.le_iff_le]

lemma abv_le_iff (x y : F) : u.abv x ≤ u.abv y ↔ u.reading x ≤ u.reading y := by
  rw [abv_eq_val, abv_eq_val, u.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : F) : u.abv x ≤ 1 ↔ u.reading x ≤ 1 := by
  simpa using u.abv_le_iff x 1

lemma on_fraction (x : F) [Fact u.resPrime.val.Prime] :
    u.reading x = Rat.padicValuation u.resPrime.val (u.decode x) := rfl

lemma int_le_one (z : ℤ) : u.reading (z:F) ≤ 1 := by
  let : Fact u.resPrime.val.Prime := ⟨u.resPrime.property⟩
  rw [on_fraction,map_intCast,Rat.padicValuation_cast]
  exact Int.padicValuation_le_one _ _

lemma int_lt_one (z : ℤ) : u.reading (z:F) < 1 ↔ (u.resPrime.val:ℤ) ∣ z := by
  let : Fact u.resPrime.val.Prime := ⟨u.resPrime.property⟩
  rw [on_fraction,map_intCast,Rat.padicValuation_cast,Int.padicValuation_lt_one_iff]

lemma nat_lt_one (n : ℕ) : u.reading (n:F) < 1 ↔ u.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, int_lt_one,Int.natCast_dvd_natCast]

lemma abv_int_lt_one (z : ℤ) : u.abv (z:F) < 1 ↔ (u.resPrime.val:ℤ) ∣ z := by
  rw [abv_eq_val, ← u.valToReal_one, u.valToReal_strictMono.lt_iff_lt,int_lt_one]

lemma abv_prime_ne (n : ℕ) (hn : n.Prime) (ne : u.resPrime.val ≠ n) :
    u.abv (n:F) = 1 := by
  let : Fact u.resPrime.val.Prime := ⟨u.resPrime.property⟩
  rw [abv_eq_val,← u.valToReal_one,u.valToReal_strictMono.injective.eq_iff,
    on_fraction,map_natCast,Rat.padicValuation_natCast,Int.padicValuation_eq_one_iff,
    Int.natCast_dvd_natCast,Nat.prime_dvd_prime_iff_eq u.resPrime.property hn]
  exact ne

lemma clear_local (x : F) (h : u.reading x ≤ 1) :
    ∃ (a : ℤ) (b : ℕ), ¬ u.resPrime.val ∣ b ∧ x * (b:F) = a := by
  let : Fact u.resPrime.val.Prime := ⟨u.resPrime.property⟩
  rw [on_fraction, Rat.padicValuation_le_one_iff] at h
  refine ⟨(u.decode x).num, (u.decode x).den, h, u.decode.injective ?_⟩
  rw [map_mul,map_natCast,map_intCast,mul_comm,Rat.den_mul_eq_num]

lemma valuation_resPrime :
    u.reading u.resPrime.val = exp (-(u.e : ℤ)) := by
  let : Fact u.resPrime.val.Prime := ⟨u.resPrime.property⟩
  rw [on_fraction,map_natCast,Rat.padicValuation_self,e,Nat.cast_one]

lemma abv_resPrime :
    u.abv u.resPrime.val = (u.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : u.abv u.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast u.resPrime.property.one_lt)

end

lemma reading_le_one (x : 𝓞 K) : v.reading (x:K) ≤ 1 := by
  obtain ⟨m,rfl⟩ := integer_coordinates v.decode.symm x
  rw [Int.coe_castRingHom,RingOfIntegers.coe_eq_algebraMap,map_intCast]
  exact v.int_le_one _

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.reading_le_one x)

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
