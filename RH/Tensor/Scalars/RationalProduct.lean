module
public import RH.Prices.Places.Extension.PrimeBase
import Mathlib.Data.Nat.Factorization.Induction

/-! A finite list of rational primes can charge an integer at most its logarithm. -/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.PrimeBase
open NumberField

variable {K : Type} [Field K] [NumberField K] (s : Finset (FinPlace K))

private theorem prime_cost (p : ℕ) (hp : p.Prime) :
    0 ≤ (∑ v : s, Real.log (v.val.abv (p:K))) + Real.log p := by
  classical
  have zero (v : s) (hne : v.val.resPrime.val ≠ p) :
      Real.log (v.val.abv (p:K)) = 0 := by
    rw [v.val.abv_prime_ne p hp hne,Real.log_one]
  by_cases z : ∃ v : s, v.val.resPrime.val = p
  · obtain ⟨v,hv⟩ := z
    rw [Finset.sum_eq_single v]
    · rw [← hv,v.val.abv_resPrime,Real.log_inv,neg_add_cancel]
    · exact fun w _ ne => zero w (fun h => ne (Subtype.ext (unique_fin (h.trans hv.symm))))
    · simp
  rw [Finset.sum_eq_zero fun v _ => zero v (fun h => z ⟨v,h⟩),zero_add]
  exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem cost (n : ℕ) :
    0 ≤ (∑ v : s, Real.log (v.val.abv (n:K))) + Real.log n := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    by_cases hn : n = 0
    · simp [hn]
    have kp : (p:K) ≠ 0 := by exact_mod_cast hp.ne_zero
    have kn : (n:K) ≠ 0 := by exact_mod_cast hn
    simp_rw [Nat.cast_mul, map_mul, Real.log_mul (by exact_mod_cast hp.ne_zero : (p:ℝ) ≠ 0)
      (by exact_mod_cast hn : (n:ℝ) ≠ 0)]
    rw [Finset.sum_congr rfl (g:=fun v : s => Real.log (v.val.abv (p:K)) +
      Real.log (v.val.abv (n:K))) (fun v _ => Real.log_mul
        (v.val.abv.pos kp).ne' (v.val.abv.pos kn).ne'), Finset.sum_add_distrib]
    linarith only [prime_cost s p hp, ih]

theorem retained [PrimeBase K] (σ : K →+* ℂ) (x : K) (hi : IsIntegral ℤ x) :
    0 ≤ (∑ v : s, v.val.place.weight * Real.log (v.val.abv x)) + Real.log ‖σ x‖ := by
  simp only [fin_weight,one_mul]
  obtain ⟨m,hm⟩ := integers (⟨x,hi⟩:𝓞 K)
  have h : (m:K) = x := by
    have e := congrArg (algebraMap (𝓞 K) K) hm
    rw [Int.coe_castRingHom,map_intCast] at e
    exact e
  rw [← h]
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg m <;>
    simpa only [Int.cast_natCast,Int.cast_neg,map_neg_eq_map,map_neg,norm_neg,
      map_natCast,Complex.norm_natCast] using cost s n

end OAI.NumberTheory.Transcendence.Arith.PrimeBase
