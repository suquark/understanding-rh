module
public import RH.Coefficients.Sectors.HeatGrid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Additional statements after installing the weighted wire proof. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

/-- An occupied group of largest weight gives the lower bound for the total.
The upper bound charges at most one logarithm of the number of groups. -/
theorem weighted_groups {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (M A : ι → ℝ) (hm : ∀ i ∈ S, 0 < M i) {d : ℝ} (hd : 0 < d) :
    (∀ i ∈ S, d * log (M i) - A i ≤
      d * log (∑ j ∈ S, M j * exp (-A j / d))) ∧
    ∃ i ∈ S, d * log (∑ j ∈ S, M j * exp (-A j / d)) ≤
      d * log (M i) - A i + d * log S.card := by
  let w (i : ι) := M i * exp (-A i / d)
  have pos (i) (hi : i ∈ S) : 0 < w i := mul_pos (hm _ hi) (exp_pos _)
  have eq (i) (hi : i ∈ S) : d * log (M i) - A i = d * log (w i) := by
    unfold w
    rw [log_mul (hm i hi).ne' (exp_pos _).ne', log_exp]
    field_simp
    ring
  constructor
  · intro i hi
    rw [eq i hi]
    exact mul_le_mul_of_nonneg_left
      (log_le_log (pos i hi) (single_le_sum (f := w) (fun j hj => (pos j hj).le) hi)) hd.le
  · obtain ⟨i,hi,h⟩ := S.exists_max_image w hs
    refine ⟨i,hi,?_⟩
    have hw : S.sum w ≤ S.card * w i := by
      simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul w (w i) h
    have cp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
    rw [eq i hi, add_comm (d * log (w i)), ← mul_add, ← log_mul cp.ne' (pos i hi).ne']
    exact mul_le_mul_of_nonneg_left (log_le_log (sum_pos pos hs) hw) hd.le

/-- The logarithm of the total minus the maximum, both per copy. -/
theorem finite_bound {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (M A : ι → ℝ) (hm : ∀ i ∈ S, 0 < M i) {d : ℝ} (hd : 0 < d)
    {N : ℕ} (hn : 0 < N) :
    let gap := d / N * log (∑ i ∈ S, M i * exp (-A i / d)) -
      S.sup' hs (fun i => (d * log (M i) - A i) / N)
    0 ≤ gap ∧ gap ≤ d * log S.card / N := by
  obtain ⟨lo,i,hi,up⟩ := weighted_groups S hs M A hm hd
  let f (i) := (d * log (M i) - A i) / N
  dsimp only
  rw [div_mul_eq_mul_div]
  constructor
  · exact sub_nonneg.mpr (sup'_le hs f fun j hj =>
      div_le_div_of_nonneg_right (lo j hj) (by positivity))
  · rw [sub_le_iff_le_add']
    have item := le_sup' f hi
    exact (div_le_div_of_nonneg_right up (Nat.cast_nonneg N)).trans
      (by rw [add_div]; exact add_le_add (show f i ≤ _ from item) le_rfl)

/-- Wire rate in the binomial notation of the manuscript. -/
theorem wire_fixed_choose {d B a : ℝ} (hd : 0 ≤ d) (hb : d ≤ B) (ha : 0 < a)
    {N K : ℕ} (hn : 0 < N) (cut : (N:ℝ)*B ≤ K*a) :
    let F := if d = 0 then 0 else d * log (1 / (1 - exp (-a/d)))
    let P := (range (K+1)).sup' (occupied K) (fun k =>
      (d * log ((N+k-1).choose k) - a*k) / N)
    0 ≤ F-P ∧ F-P ≤ B * log (2*(K:ℝ)+1) / N := by
  have h : (if d = 0 then 0 else d * log (1 / (1 - exp (-a/d)))) =
      Word.wireValue d (-a) := by
    by_cases e : d = 0 <;> simp [Word.wireValue,e]
  have r : bestRate d a N K = (range (K+1)).sup' (occupied K) (fun k =>
      (d * log ((N+k-1).choose k) - a*k) / N) := by
    refine congrArg ((range (K+1)).sup' (occupied K)) (funext fun k => ?_)
    simp [Word.wireRate,Word.card,sub_eq_add_neg]
  dsimp only
  rw [h,← r]
  exact wire_fixed hd hb ha hn cut

/-- A partition of all words, with the same total charge on each fibre. -/
theorem all_words {J T : Type*} [Fintype J] [DecidableEq T]
    (N : ℕ) (g : (Fin N → J) → T) (S : Finset T) (a : J → ℝ) (A : T → ℝ)
    (mem : ∀ w, g w ∈ S) (charge : ∀ w, A (g w) = ∑ i, a (w i)) (d : ℝ) :
    (∑ t ∈ S, ((univ.filter fun w => g w = t).card : ℝ) * exp (-A t / d))
       = (∑ j, exp (-a j / d))^N := by
  have h := sum_fiberwise_of_maps_to' (s := univ) (g := g)
    (fun w _ => mem w) (fun t => exp (-A t / d))
  simp only [sum_const,nsmul_eq_mul] at h
  rw [h,Fintype.sum_pow]
  refine sum_congr rfl fun w _ => ?_
  rw [charge,← sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
  simp only [div_eq_mul_inv]

/-- The alphabet version with natural-logarithmic prices per letter. -/
theorem all_words_bound {J T : Type*} [Fintype J] [Nonempty J] [DecidableEq T]
    {N : ℕ} (hn : 0 < N) (g : (Fin N → J) → T) (S : Finset T)
    (a : J → ℝ) (A : T → ℝ) (mem : ∀ w, g w ∈ S)
    (used : ∀ t ∈ S, ∃ w, g w = t) (charge : ∀ w, A (g w) = ∑ i, a (w i))
    {d : ℝ} (hd : 0 < d) :
    let hs : S.Nonempty := ⟨_, mem (Classical.arbitrary _)⟩
    let P := S.sup' hs fun t =>
      (d * log ((univ.filter fun w => g w = t).card : ℝ) - A t) / N
    0 ≤ d * log (∑ j, exp (-a j / d)) - P ∧
    d * log (∑ j, exp (-a j / d)) - P ≤ d * log S.card / N := by
  have hs : S.Nonempty := ⟨_, mem (Classical.arbitrary _)⟩
  have hm (t) (ht : t ∈ S) : (0:ℝ) < (univ.filter fun w => g w = t).card := by
    obtain ⟨w,h⟩ := used t ht
    exact_mod_cast card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have bound := finite_bound S hs _ A hm hd hn
  dsimp only at bound ⊢
  rw [all_words N g S a A mem charge, log_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at bound
  exact bound

end OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
end
