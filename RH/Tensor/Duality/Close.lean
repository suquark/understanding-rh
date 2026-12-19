module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Duality.Kernel
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! If every point misses at least one coordinate, the sum on the translate
is smaller than just the term at zero on the original group. -/

@[expose] public noncomputable section
open MeshCircle Finset
namespace MeshFourier

private lemma phase_norm (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma band_bound (m : ℕ) (r : ℝ) : ‖band m r‖ ≤ m := by
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

private lemma small_band (m : ℕ) (hm : 0 < m) (r : ℝ)
    (miss : ∀ a : ℤ, 1/(m:ℝ) < |r-a|) : 2 * ‖band m r‖ < m := by
  have h (i : ℕ) : phase (i*r) = phase r ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,phase_add,ih,pow_succ]
  have limit : ‖band m r‖ * ‖phase r - 1‖ ≤ 2 := by
    rw [← norm_mul, band]
    simp only [h]
    rw [Fin.sum_univ_eq_sum_range (fun i => phase r ^ i),geom_sum_mul]
    exact (norm_sub_le _ _).trans (by norm_num [norm_pow,phase_norm])
  obtain ⟨a,ha⟩ := gap r
  have chord : 4*|r-a| ≤ ‖phase r - 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,sq_abs,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
        Complex.normSq_eq_norm_sq,phase_norm,map_one,mul_one]
    linarith only [ha]
  have far := (div_lt_iff₀ (by positivity : (0:ℝ)<m)).mp (miss a)
  by_contra! bad
  nlinarith only [far,limit,mul_le_mul chord bad (by positivity) (by positivity)]

private lemma power_nonneg {I : Type} [Fintype I] (v : I → ℝ) (m k : ℕ) :
    0 ≤ power m k v := pow_nonneg (prod_nonneg fun _ _ => sq_nonneg _) _

private lemma power_drop {I : Type} [Fintype I] (v : I → ℝ) (m k : ℕ)
    (hm : 0 < m) (hk : 0 < k) (i : I)
    (miss : ∀ a : ℤ, 1/(m:ℝ) < |v i-a|) :
    2^k * power m k v < power m k (0 : I → ℝ) := by
  classical
  unfold power
  rw [← mul_pow]
  refine pow_lt_pow_left₀ ?_ (mul_nonneg (by norm_num) (prod_nonneg fun _ _ => sq_nonneg _)) hk.ne'
  have zero : ‖band m 0‖ = m := by simp [band]
  simp only [Pi.zero_apply, zero]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun _ => (m:ℝ)^2) (mem_univ i),
    ← mul_assoc]
  have a : 2 * ‖band m (v i)‖^2 < (m:ℝ)^2 := by
    have p := pow_lt_pow_left₀ (small_band m hm (v i) miss) (by positivity) (by decide : 2 ≠ (0:ℕ))
    nlinarith only [p,sq_nonneg ‖band m (v i)‖]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sq_nonneg _)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (band_bound m (v j)) _)) (by positivity)) ?_
  exact mul_lt_mul_of_pos_right a (prod_pos fun _ _ => by positivity)

/-- The test width is m*k, where 2^k covers the size of the group.
Every coordinate then comes within 1/m of an integer at one common point. -/
theorem close {I G : Type} [Fintype I] [Fintype G] [AddGroup G]
    (u : G → I → ℝ) (t : I → ℝ) (m k : ℕ)
    (hm : 0 < m) (hk : 0 < k) (card : Fintype.card G ≤ 2^k) (zero : u 0 = 0)
    (hu : ∀ (z : I → ℤ) (g h : G), phase (angle z (u (g+h))) =
      phase (angle z (u g)) * phase (angle z (u h)))
    (ht : ∀ z : I → ℤ, (∀ i, |(z i : ℝ)| ≤ (m:ℝ)*k) →
      (∀ g, phase (angle z (u g)) = 1) → phase (angle z t) = 1) :
    ∃ g : G, ∀ i, ∃ a : ℤ, |(t i + u g i) - a| ≤ 1/(m:ℝ) := by
  by_contra! miss
  have less : ∑ g, 2^k * power m k (t+u g) < ∑ _ : G, power m k (0 : I → ℝ) := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun g _ => ?_
    obtain ⟨i,hi⟩ := miss g
    exact power_drop _ m k hm hk i hi
  rw [← mul_sum, translate u t m k hu ht,sum_const,card_univ,nsmul_eq_mul] at less
  have lo := single_le_sum (f := fun g => power m k (u g))
    (fun _ _ => power_nonneg _ _ _) (mem_univ 0)
  rw [zero] at lo
  exact less.not_ge (mul_le_mul (by exact_mod_cast card) lo (power_nonneg _ _ _) (by positivity))

end MeshFourier
