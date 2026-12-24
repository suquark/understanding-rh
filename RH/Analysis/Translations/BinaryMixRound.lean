import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! At every step use the same shift at every marked point. Maximizing
the weighted sum of the new contributions keeps the total product bounded. -/
noncomputable section
open Finset Real
namespace Disk.Binary.Mix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]

private lemma log_step {x : ℝ} (h : -(1/2) ≤ x) :
    x - 2*x^2 ≤ log (1+x) := by
  have hx : 0 < 1+x := by linarith
  refine le_trans ?_ (one_sub_inv_le_log_of_pos hx)
  apply le_of_mul_le_mul_right _ hx
  rw [sub_mul,sub_mul,inv_mul_cancel₀ hx.ne']
  nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith)]

/-- Round one row at a time. Only a nonnegative subprobability is required. -/
theorem round_finite (E : Finset ℝ) (w : ι → κ → ℝ) (g : ι → κ → ℝ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j ≤ 1)
    {M a N : ℝ} (hg : ∀ s ∈ E, ∀ i j, g i j s ∈ Set.Icc 0 M)
    (ha : 0 < a) (hsmall : a*M ≤ 1/2) (hn : (E.card:ℝ) ≤ N) :
    ∃ e : ι → κ, ∀ s ∈ E, a*((∑ i, ∑ j, w i j * g i j s) - ∑ i, g i (e i) s)
      ≤ log N + 2 * Fintype.card ι * (a*M)^2 := by
  classical
  let f i s := ∑ j, w i j * g i j s
  let x i j s := a*(f i s - g i j s)
  have bound s (h : s ∈ E) i j : |x i j s| ≤ a*M := by
    have f0 : 0 ≤ f i s := sum_nonneg fun k _ => mul_nonneg (hw i k) (hg s h i k).1
    have f1 : f i s ≤ M := calc
      _ ≤ ∑ k, w i k * M := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hg s h i k).2 (hw i k)
      _ ≤ M := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left ((hg s h i j).1.trans (hg s h i j).2) (hs i)
    unfold x
    rw [abs_mul, abs_of_pos ha]
    refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ?_) ha.le
    constructor <;> linarith [(hg s h i j).1,(hg s h i j).2]
  have pos s (h : s ∈ E) i j : 0 < 1+x i j s := by
    linarith [(abs_le.mp ((bound s h i j).trans hsmall)).1]
  let Q (S : Finset ι) (e : ι → κ) (s : ℝ) := ∏ i ∈ S, (1+x i (e i) s)
  have Qpos S e s (h : s ∈ E) : 0 < Q S e s := prod_pos fun i _ => pos s h i (e i)
  have step (S : Finset ι) : ∃ e, ∑ s ∈ E, Q S e s ≤ N := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.choice inferInstance,by simpa [Q] using hn⟩
    | @insert i S hi ih =>
      obtain ⟨e,he⟩ := ih
      let score j := ∑ s ∈ E, Q S e s * g i j s
      obtain ⟨j,_,best⟩ := exists_max_image univ score univ_nonempty
      have priced : ∑ s ∈ E, Q S e s * f i s ≤ score j := calc
        _ = ∑ k, w i k * score k := by
          simp only [f,score,mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun s _ => mul_left_comm ..
        _ ≤ ∑ k, w i k * score j := sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (best k hk) (hw i k)
        _ ≤ score j := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (sum_nonneg fun s h =>
            mul_nonneg (Qpos S e s h).le (hg s h i j).1) (hs i)
      refine ⟨Function.update e i j,?_⟩
      have update s : Q (insert i S) (Function.update e i j) s =
          Q S e s + a*(Q S e s*f i s - Q S e s*g i j s) := by
        unfold Q
        rw [prod_insert hi, Function.update_self]
        have eq : (∏ k ∈ S, (1+x k (Function.update e i j k) s)) = Q S e s :=
          prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        rw [eq]
        unfold Q x
        ring
      simp_rw [update]
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le
        (sub_nonpos.mpr priced))).trans he
  obtain ⟨e,he⟩ := step univ
  refine ⟨e,fun s h => ?_⟩
  have upper := log_le_log (Qpos univ e s h)
    ((single_le_sum (fun u hu => (Qpos univ e u hu).le) h).trans he)
  unfold Q at upper
  rw [Real.log_prod (fun i _ => (pos s h i (e i)).ne')] at upper
  have lower (i : ι) (_ : i ∈ univ) :
      x i (e i) s - 2*(a*M)^2 ≤ log (1+x i (e i) s) := by
    have b := bound s h i (e i)
    refine le_trans ?_ (log_step (abs_le.mp (b.trans hsmall)).1)
    have sq : x i (e i) s ^ 2 ≤ (a*M)^2 := sq_le_sq.mpr (b.trans (le_abs_self _))
    linarith only [sq]
  have total := (sum_le_sum lower).trans upper
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at total
  simp only [x,← mul_sum,sum_sub_distrib,f] at total
  linarith only [total]


/-- The choice of a rational lower endpoint is immaterial. For computable
arguments it may be obtained by enclosing the input in an interval. -/
private lemma rational_lower {x δ : ℝ} (hx : 0 ≤ x) (p : 0 < δ) :
    ∃ a : ℚ, 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ x ∧ x ≤ (a:ℝ)+δ := by
  obtain ⟨r,l,u⟩ := exists_rat_btwn (sub_lt_self x p)
  by_cases h : 0 ≤ (r:ℝ)
  · exact ⟨r,h,u.le,by linarith⟩
  · refine ⟨0,by simp,by simpa,?_⟩
    push_cast
    linarith

/-- Use rational lower estimates for both the probabilities and the cell
masses. The two rounding errors together cost at most one cell bound.
Only the entries at the finitely many marks enter the greedy selection. -/
theorem round_samples [Nonempty ι] (E : Finset ℝ) (w : ι → κ → ℝ) (g : ι → κ → ℝ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j ≤ 1)
    {M a N : ℝ} (hg : ∀ s ∈ E, ∀ i j, g i j s ∈ Set.Icc 0 M)
    (hm : 0 < M) (ha : 0 < a) (hsmall : a*M ≤ 1/2) (hn : (E.card:ℝ) ≤ N) :
    ∃ e : ι → κ, ∀ s ∈ E, a*((∑ i, ∑ j, w i j * g i j s) - ∑ i, g i (e i) s - M)
      ≤ log N + 2 * Fintype.card ι * (a*M)^2 := by
  have si : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=ι))
  have sj : 0 < (Fintype.card κ:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=κ))
  let δ := 1 / (2 * (Fintype.card ι:ℝ) * Fintype.card κ)
  have hδ : 0 < δ := by unfold δ; positivity
  choose A hA using fun i j => rational_lower (hw i j) hδ
  have packets (i j s) : ∃ r : ℚ, s ∈ E →
      0 ≤ (r:ℝ) ∧ (r:ℝ) ≤ g i j s ∧ g i j s ≤ (r:ℝ)+M*δ := by
    by_cases h : s ∈ E
    · obtain ⟨r,l⟩ := rational_lower (hg _ h i j).1 (mul_pos hm hδ)
      exact ⟨r, fun _ => l⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose G hG using packets
  obtain ⟨e,fit⟩ := round_finite E (fun i j => ↑(A i j)) (fun i j s => ↑(G i j s))
    (fun i j => (hA i j).1)
    (fun i => (sum_le_sum fun j _ => (hA i j).2.1).trans (hs i))
    (fun s h i j => ⟨(hG i j s h).1,(hG i j s h).2.1.trans (hg s h i j).2⟩)
    ha hsmall hn
  refine ⟨e,fun s h => le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) (fit s h)⟩
  have part (i j) :
      w i j * g i j s ≤ (A i j:ℝ) * (G i j s:ℝ) + 2*M*δ := by
    have one : (A i j:ℝ) ≤ 1 :=
      (hA i j).2.1.trans ((single_le_sum (fun k _ => hw i k) (mem_univ j)).trans (hs i))
    have h1 := mul_le_mul_of_nonneg_right (hA i j).2.2 (hg s h i j).1
    have h2 := mul_le_mul_of_nonneg_left (hG i j s h).2.2 (hA i j).1
    linarith only [h1,h2,mul_le_mul_of_nonneg_right (hg s h i j).2 hδ.le,
      mul_le_of_le_one_left (mul_pos hm hδ).le one]
  have bound := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => part i j
  have total : (∑ _i : ι, ∑ _j : κ, 2*M*δ) = M := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    unfold δ
    field_simp
  simp_rw [sum_add_distrib] at bound
  rw [total] at bound
  have picked : (∑ i, (G i (e i) s:ℝ)) ≤ ∑ i, g i (e i) s :=
    sum_le_sum fun i _ => (hG i (e i) s h).2.1
  linarith only [bound,picked]


end Disk.Binary.Mix
