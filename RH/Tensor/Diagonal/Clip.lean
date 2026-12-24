module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Diagonal.Near
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clipping a product of numerical expansions

Use one denominator class for each negative exponent and one for
all nonnegative exponents together. Bound the latter by subtraction.
Discard classes with excessive total denominator before the parity test.

See `combined_product` and `Params.joint_shrink`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

omit [Fintype I] in
theorem prod_two_zpow (s : Finset I) (e : I → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem err_eq_zpow (n : ℕ) : err n = 2 ^ (-(n : ℤ)) := by
  rw [err, zpow_neg, zpow_natCast]

omit [Fintype I] in
theorem abs_prod_le_two_zpow {s : Finset I} {f : I → ℝ} {e : I → ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e i) {m : ℤ} (hm : ∑ i ∈ s, e i ≤ m) :
    |∏ i ∈ s, f i| ≤ 2 ^ m := by
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  rw [← prod_two_zpow]
  apply le_trans (map_prod absHom f _).le
  exact prod_le_prod₀ (fun i _ => abs_nonneg _) h

/-! Bounds on a whole group of products of the same denominator. -/
def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
section
variable {k l : ℤ} {x y : ℝ}

theorem Below.mono (h : Below k x) (e : k ≤ l) : Below l x :=
  le_trans h (zpow_le_zpow_right₀ (by norm_num) e)

theorem Below.zero (k) : Below k 0 := by unfold Below; rw [abs_zero]; exact zpow_nonneg (by norm_num) _
theorem Below.pow (k) : Below k ((2:ℝ)^k) :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le

theorem Below.int {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below, zpow_natCast]
  exact_mod_cast h

theorem Below.neg (h : Below k x) : Below k (-x) := by rwa [Below,abs_neg]

theorem Below.add (h : Below k x) (j : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add h j)

theorem Below.sub (h : Below k x) (j : Below k y) : Below (k+1) (x-y) := h.add j.neg

theorem Below.mul (h : Below k x) (j : Below l y) : Below (k+l) (x*y) := by
  rw [Below, abs_mul, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]
  exact mul_le_mul h j (abs_nonneg _) (zpow_nonneg (by norm_num) _)

theorem Below.sum {I : Type} [Fintype I] {f : I → ℝ}
    (h : ∀ i, Below k (f i)) {n : ℕ} (hc : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast]
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℝ)^k) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)

end

/-- Binary denominator exponent and loss per factor. -/
def denom (e : ℤ) := max (-e) 0

def lossUnit (C w : ℕ) : ℕ := 4*(C+2)*w

def Combined (C w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  (∑ i, denom (e i)) - d ≤ lossUnit C w * (N : ℤ) ∧ d + ∑ i, e i ≤ 0

instance (C w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Combined C w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem Near.omit_pos {d : ℤ} (hd : 0 < d) (v : ℤ) :
    Near 0 (2 ^ d * v) 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, d = n + 1 := ⟨(d - 1).toNat, by omega⟩
  refine ⟨2 ^ n * v, ?_⟩
  rw [hn, zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [abs_nonpos_iff]
  ring

omit [Fintype I] in
theorem Near.omit_pos_sum (s : Finset I) (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * (v i : ℝ)) (∑ i ∈ s with e i ≤ 0, 2 ^ e i * (v i : ℝ)) := by
  rw [sum_filter]
  have zero : (0 : ℝ) = ∑ _i ∈ s, 0 := by simp
  nth_rw 1 [zero]
  apply Near.sum
  intro i _
  split
  · exact Near.refl _
  · exact Near.omit_pos (by omega) _

/-- All terms with nonnegative powers are in one class.
Bound that class by subtracting the terms with negative powers. -/
private theorem denominator_group {n : ℕ} (t : ℤ) (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2^n) (hv : ∀ j, |v j| ≤ 2^n)
    (hc : Fintype.card I ≤ 2^n) (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    Below (2*(n:ℤ)+1-t) (∑ j with denom (e j) = t, (2:ℝ)^e j * (v j:ℝ)) := by
  have small (P : I → Prop) [DecidablePred P] (a : ℤ) (h : ∀ j, P j → e j ≤ a) :
      Below (2*(n:ℤ)+a) (∑ j with P j, (2:ℝ)^e j * (v j:ℝ)) := by
    rw [sum_filter]
    refine (Below.sum (k := a+n) (fun j => ?_) hc).mono (by omega)
    split
    · exact ((Below.pow _).mul (Below.int (hv j))).mono (add_le_add (h j ‹_›) le_rfl)
    · exact Below.zero _
  by_cases ht : t = 0
  · subst t
    rw [← sum_filter_add_sum_filter_not univ (fun j => denom (e j) = 0)] at he
    rw [← sub_eq_of_eq_add he,sub_zero]
    refine Below.sub ((show Below (n:ℤ) x by rwa [Below,zpow_natCast]).mono (by omega)) ?_
    exact (small _ 0 (by intro j h; unfold denom at h; omega)).mono (by omega)
  exact (small _ (-t) (by intro j h; unfold denom at h; omega)).mono (by omega)

/-- The loss test acts on whole denominator classes. The parity test acts on single products. -/
theorem combined_product [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (C w N : ℕ) (d : ℤ) (e v : (i : I) → J i → ℤ) (x : I → ℝ)
    (hw : 0 < w) (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2 ^ (C*w))
    (hx : ∀ i, |x i| ≤ 2 ^ (C*w))
    (hv : ∀ i j, |v i j| ≤ 2 ^ (C*w))
    (he : ∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) :
    Near (err (C*w*N))
      (2 ^ d * ∏ i, x i)
      (∑ j : ∀ i, J i with Combined C w N d (fun i => e i (j i)),
        2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  classical
  let n := C*w
  let f (i : I) (k : J i) := (2:ℝ) ^ e i k * (v i k : ℝ)
  let tag (j : ∀ i, J i) (i : I) := denom (e i (j i))
  let good (j : ∀ i, J i) := (∑ i, tag j i) - d ≤ lossUnit C w * (N:ℤ)
  let term (j : ∀ i, J i) : ℝ :=
    2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)
  have mid : Near (err (C*w*N)) (2 ^ d * ∏ i, x i) (∑ j with good j, term j) := by
    have identity : 2 ^ d * ∏ i, x i = ∑ j, term j := by
      simp only [he, Fintype.prod_sum, mul_sum, term, prod_mul_distrib,
        prod_two_zpow, Int.cast_prod, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    apply Near.of_abs
    rw [identity, ← sum_filter_add_sum_filter_not univ good, add_sub_cancel_left, err_eq_zpow]
    let out := univ.filter (fun j => ¬good j)
    have count : #(out.image tag) ≤ 2^(n*N) := by
      refine card_image_le.trans ((card_filter_le ..).trans ?_)
      rw [card_univ,Fintype.card_pi]
      refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hJ i)).trans ?_
      rw [prod_const,card_univ, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hI)
    rw [← sum_fiberwise_of_maps_to (t := out.image tag) (g := tag)
      (fun _ h => mem_image_of_mem _ h), ← sum_attach]
    refine (Below.sum (k := -2*(n:ℤ)*N) (n := n*N) (fun t => ?_)
      (by rwa [Fintype.card_coe])).mono (by unfold n; push_cast; linarith)
    obtain ⟨t,ht⟩ := t
    have costly : (lossUnit C w:ℤ)*N < (∑ i, t i) - d := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact not_le.mp (mem_filter.mp hj).2
    have full : out.filter (tag · = t) = univ.filter (tag · = t) := by
      ext j
      simp only [out,mem_filter,mem_univ,true_and,good]
      exact and_iff_right_of_imp (by intro h; rw [h]; exact not_le.mpr costly)
    have group : (∏ i, ∑ k with denom (e i k) = t i, f i k) =
        ∑ j with tag j = t, ∏ i, f i (j i) := by
      simp only [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero]
      exact sum_congr rfl fun j _ => by simp [funext_iff,tag]
    have val (j : ∀ i, J i) : term j = 2 ^ d * ∏ i, f i (j i) := by
      simp only [term, f, prod_mul_distrib, prod_two_zpow, Int.cast_prod,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    rw [full]
    simp_rw [val, ← mul_sum, ← group]
    refine ((Below.pow d).mul (l := -2*(n:ℤ)*N-d) ?_).mono (by omega)
    apply abs_prod_le_two_zpow (e := fun i => 2*(n:ℤ)+1-t i)
    · exact fun i _ => denominator_group (t i) _ _ _ (hx i) (hv i) (hJ i) (he i)
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    have card := mul_le_mul_of_nonneg_right
      (show (Fintype.card I:ℤ) ≤ N by exact_mod_cast hI) (show 0 ≤ 2*(n:ℤ)+1 by positivity)
    have slack : 4*(n:ℤ)+1 ≤ lossUnit C w := by
      unfold n lossUnit
      push_cast
      linarith
    linarith only [card,costly,mul_le_mul_of_nonneg_right slack (by positivity : (0:ℤ) ≤ N)]
  have z := Near.omit_pos_sum (univ.filter good)
    (fun j => d + ∑ i, e i (j i)) (fun j => ∏ i, v i (j i))
  rw [filter_filter] at z
  simpa only [Combined, add_zero] using mid.trans z

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
