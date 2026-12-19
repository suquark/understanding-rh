import Mathlib.Analysis.SpecialFunctions.Exp
open Finset Real
noncomputable section
namespace Fractional
variable {ι κ τ : Type} {K : Finset κ} {T : Finset τ}

/-- Affine in each row of weights separately. Missing mass goes to a zero score. -/
lemma extend (I : Finset ι) (hk : K.Nonempty)
    (g : ι → κ → τ → ℝ) (w : ι → κ → ℝ) (B : ℝ)
    (nn : ∀ i, ∀ k ∈ K, ∀ s ∈ T, 0 ≤ g i k s)
    (bd : ∀ i, ∀ k ∈ K, ∀ s ∈ T, g i k s ≤ B)
    (wn : ∀ i, ∀ k ∈ K, 0 ≤ w i k) (ws : ∀ i, ∑ k ∈ K, w i k ≤ 1)
    (b : τ → ℝ) (hb : ∀ s ∈ T, 0 ≤ b s) (L : ℝ)
    (test : ∀ a : ι → κ, (∀ i, a i ∈ K) →
      L ≤ ∑ s ∈ T, b s * ∏ i ∈ I, (B - g i (a i) s)) :
    L ≤ ∑ s ∈ T, b s * ∏ i ∈ I, (B - ∑ k ∈ K, w i k * g i k s) := by
  classical
  induction I using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨k,h⟩ := hk
    simpa using test (fun _ => k) (fun _ => h)
  | @insert i I hi ih =>
    let r (s : τ) := ∏ j ∈ I, (B - ∑ k ∈ K, w j k * g j k s)
    have one (k : κ) (h : k ∈ K) : L ≤ ∑ s ∈ T, b s * (B - g i k s) * r s := by
      apply ih (fun s => b s * (B - g i k s))
        (fun s hs => mul_nonneg (hb s hs) (sub_nonneg.mpr (bd i k h s hs)))
      intro a ha
      refine (test (Function.update a i k) (by
        intro j; by_cases e : j = i
        · simpa [e] using h
        · simpa [e] using ha j)).trans_eq ?_
      apply sum_congr rfl
      intro s _
      rw [prod_insert hi,Function.update_self,← mul_assoc]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    have rp (s : τ) (hs : s ∈ T) : 0 ≤ r s := by
      apply prod_nonneg
      intro j _
      apply sub_nonneg.mpr
      obtain ⟨k,h⟩ := hk
      calc
        _ ≤ ∑ l ∈ K, w j l * B := sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (bd j l hl s hs) (wn j l hl)
        _ ≤ B := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left ((nn j k h s hs).trans (bd j k h s hs)) (ws j)
    let F (k : κ) := ∑ s ∈ T, b s * g i k s * r s
    obtain ⟨k,h,top⟩ := exists_max_image K F hk
    have fp : 0 ≤ F k := sum_nonneg fun s hs =>
      mul_nonneg (mul_nonneg (hb s hs) (nn i k h s hs)) (rp s hs)
    have av : ∑ j ∈ K, w i j * F j ≤ F k := calc
      _ ≤ ∑ j ∈ K, w i j * F k := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (top j hj) (wn i j hj)
      _ ≤ F k := by rw [← sum_mul]; exact mul_le_of_le_one_left fp (ws i)
    have id : (∑ s ∈ T, b s * (∑ j ∈ K, w i j * g i j s) * r s) =
        ∑ j ∈ K, w i j * F j := by
      unfold F
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring
    simp only [prod_insert hi,← mul_assoc]
    change L ≤ ∑ s ∈ T, b s * (B - ∑ j ∈ K, w i j * g i j s) * r s
    refine (one k h).trans ?_
    simp only [mul_sub,sub_mul,sum_sub_distrib,id]
    exact sub_le_sub_left av _

lemma factor_bound {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    exp (-x) ≤ 1 + y^2 - x := by
  have u : 0 ≤ 1 + y^2 - x := by nlinarith [sq_nonneg (x - 1/2)]
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm _ (exp x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp x) u)
  calc
    (1:ℝ) ≤ (x+1)*(1+x^2-x) := by nlinarith [show 0 ≤ x^3 by positivity]
    _ ≤ _ := by gcongr

/-- A lower bound from *one* witnessing station for each integral pattern
extends to the whole product of simplices. The output is a bound on a
sum over stations. No pattern approximating the fractional scores is chosen. -/
theorem window_sum (I : Finset ι) (hk : K.Nonempty)
    (g : ι → κ → τ → ℝ) (w : ι → κ → ℝ) {M θ A : ℝ} (ht : 0 < θ)
    (hg : ∀ i, ∀ k ∈ K, ∀ s ∈ T, g i k s ∈ Set.Icc 0 M)
    (wn : ∀ i, ∀ k ∈ K, 0 ≤ w i k) (ws : ∀ i, ∑ k ∈ K, w i k ≤ 1)
    (test : ∀ a : ι → κ, (∀ i, a i ∈ K) →
      ∃ s ∈ T, ∑ i ∈ I, g i (a i) s ≤ A) :
    exp (-(θ*A)) ≤ ∑ s ∈ T, exp (I.card * (θ*M)^2 -
        θ * ∑ i ∈ I, ∑ k ∈ K, w i k * g i k s) := by
  let B := 1 + (θ*M)^2
  have low (i : ι) (k : κ) (h : k ∈ K) (s : τ) (hs : s ∈ T) :
      exp (-(θ*g i k s)) ≤ B - θ*g i k s :=
    factor_bound (mul_nonneg ht.le (hg i k h s hs).1)
      (mul_le_mul_of_nonneg_left (hg i k h s hs).2 ht.le)
  have bd (i : ι) (k : κ) (h : k ∈ K) (s : τ) (hs : s ∈ T) :
      θ*g i k s ≤ B := sub_nonneg.mp ((exp_pos _).le.trans (low i k h s hs))
  have h := extend (T:=T) I hk (fun i k s => θ*g i k s) w B
    (fun i k h s hs => mul_nonneg ht.le (hg i k h s hs).1)
    bd wn ws (fun _ => 1) (by simp) (exp (-(θ*A)))
  simp only [one_mul] at h
  refine (h ?_).trans ?_
  · intro a ha
    obtain ⟨s,hs,p⟩ := test a ha
    refine le_trans ?_ (single_le_sum (f:=fun s => ∏ i ∈ I, (B - θ*g i (a i) s))
      (fun t ht' => prod_nonneg fun i _ => sub_nonneg.mpr (bd i _ (ha i) t ht')) hs)
    refine (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left p ht.le))).trans ?_
    rw [mul_sum,← sum_neg_distrib,exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => low i _ (ha i) _ hs
  apply sum_le_sum
  intro s hs
  rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib,exp_sum]
  apply prod_le_prod₀
  · intro i _
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ k ∈ K, w i k * B := sum_le_sum fun k h =>
        mul_le_mul_of_nonneg_left (bd i k h s hs) (wn i k h)
      _ ≤ B := by rw [← sum_mul]; exact mul_le_of_le_one_left (by unfold B; positivity) (ws i)
  intro i _
  refine le_trans ?_ (add_one_le_exp _)
  simp only [B,mul_sum,mul_left_comm θ]
  exact le_of_eq (by ring)

theorem direct (I : Finset ι) (hk : K.Nonempty)
    (g : ι → κ → τ → ℝ) (w : ι → κ → ℝ) {M θ A ε : ℝ} (ht : 0 < θ)
    (hg : ∀ i, ∀ k ∈ K, ∀ s ∈ T, g i k s ∈ Set.Icc 0 M)
    (wn : ∀ i, ∀ k ∈ K, 0 ≤ w i k) (ws : ∀ i, ∑ k ∈ K, w i k ≤ 1)
    (test : ∀ a : ι → κ, (∀ i, a i ∈ K) →
      ∃ s ∈ T, ∑ i ∈ I, g i (a i) s ≤ A)
    (size : (T.card : ℝ) ≤ exp (θ*ε - I.card*(θ*M)^2)) :
    ∃ s ∈ T, ∑ i ∈ I, ∑ k ∈ K, w i k * g i k s ≤ A + ε := by
  have h := window_sum I hk g w ht hg wn ws test
  by_contra! big
  have ne : T.Nonempty := by
    obtain ⟨k,hk⟩ := hk
    obtain ⟨s,hs,_⟩ := test (fun _ => k) (fun _ => hk)
    exact ⟨s,hs⟩
  let y := I.card*(θ*M)^2 - θ*(A+ε)
  apply (lt_irrefl (exp (-(θ*A))))
  refine lt_of_le_of_lt h (lt_of_lt_of_le (b:=∑ _s ∈ T, exp y) ?_ ?_)
  · exact sum_lt_sum_of_nonempty ne fun s hs => exp_lt_exp.mpr
      (sub_lt_sub_left (mul_lt_mul_of_pos_left (big s hs) ht) _)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; unfold y; congr 1; ring
end Fractional
