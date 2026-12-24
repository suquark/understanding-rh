import RH.Primes.Tests.BinaryEndGaps
import RH.Analysis.Translations.BinaryMix
import RH.Analysis.PrimeCounts.BinaryMomentCore

/-! A finite version of the translated coefficient estimate with a strict
exceptional length. Here t ≥ α is enough for all the analytic cutoffs.
The hypotheses on the prime sets are inequalities for the integer tests
at the same value of t. -/

noncomputable section
open Filter Real MeasureTheory
namespace Disk.Binary

private lemma square_binary {t : ℕ} (h : 4 ≤ t) : t^2 ≤ b t := by
  unfold b
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ (2:ℕ) t]; nlinarith

private theorem analytic_scale {J t : ℕ} {α : ℝ}
    (hα : 36 ≤ α * (primeDelta J)^2) (ht : α ≤ t) :
    0 < t ∧ 2 < b t ∧ log (U J t) ≤ b t ∧ t ≤ T J t := by
  have size : 36 * (4*(J:ℝ)+200)^2 ≤ α := by
    unfold primeDelta at hα
    field_simp at hα
    exact hα
  have coef : 2 * (J:ℝ)+102 ≤ t := by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
  have t4 : 4 ≤ t := by exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) J] : (4:ℝ) ≤ t)
  have tb : t < b t := Nat.lt_two_pow_self
  have lb : 1/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    exact h
  have ub : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hT : T J t = (2*(J:ℝ)+100)*log (b t) := primeLog J (by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · have b0 : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
    have x0 : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
    calc
      _ = (2*(J:ℝ)+102)*log (b t) := by
        rw [U, Nat.cast_mul, Nat.cast_pow, log_mul x0.ne' (by positivity),
          X_cast, log_pow, ← T, hT]
        push_cast
        ring
      _ ≤ (t:ℝ)*t := by
        rw [Mix.log_b]
        exact mul_le_mul coef (mul_le_of_le_one_right (by positivity) ub)
          (by positivity) (by positivity)
      _ ≤ (b t:ℝ) := by rw [←sq]; exact_mod_cast square_binary t4
  · rw [hT,Mix.log_b,←mul_assoc,mul_comm _ (t:ℝ),mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) J])

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Choose one vector for one degree before testing any dilation. -/
theorem moment_vector {J t k : ℕ} {α : ℝ}
    (hα : 36 ≤ α * (primeDelta J)^2) (ht : α ≤ t) (hk : |(k:ℝ)-α*T J t| ≤ t) :
    ∃ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) ∧
      ∀ u ∈ Set.Icc 0 (log (b t)), primeSum α (log 2) u k ≤
        (∑ p ∈ selected J t e (exp u), dLog p) + 2/m J t := by
  obtain ⟨pt,hb,hU,hT⟩ := analytic_scale hα ht
  have lb := log_pos (show 1 < (b t:ℝ) by exact_mod_cast (by omega : 1 < b t))
  obtain ⟨antiA,rangeA,restore⟩ := smooth_window (J:=J) (b:=b t) (by omega)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    hα (ht.trans hT) (hk.trans hT)
  obtain ⟨e,he,fit⟩ := Mix.common_choice pt hb hU (left α (T J t) k) antiA rangeA
  refine ⟨e,he,?_⟩
  intro u hu
  have mid := fit u ⟨(neg_nonpos.mpr lb.le).trans hu.1,hu.2⟩
    (fun y => -log (b t) < y ∧ y ≤ log (b t)) (fun _ h => h)
  rw [cell_sum] at mid
  exact (restore u hu.1).trans ((add_le_add_left mid _).trans_eq (by unfold m; ring))

lemma moment_pass {m : ℕ} (hm : 0 < m) {P : Finset Nat.Primes} {y : ℝ}
    (hy : y ≤ (∑ p ∈ P, dLog p) + 2/m) (pass : Pass m P) :
    y - log 2 ≤ (32*log m+2)/m := by
  rw [add_div]
  linarith only [hy,(pass_iff hm _).mp pass]

/-- Test the merged rational marks, including both endpoints. -/
def jointSample (J t r : ℕ) (e : Fin r → Fin (C J t) → ℤ) (l d : ℚ) : Option ℚ :=
  let E := insert l (insert d (Finset.univ.biUnion fun j => marks J t (e j)))
  let S := E.filter fun s => l ≤ s ∧ s ≤ d ∧ ∀ j, passAt J t (e j) s = true
  if h : S.Nonempty then some (S.min' h) else none

theorem jointSample_ok {J t r : ℕ} (e : Fin r → Fin (C J t) → ℤ) {l d : ℚ} {x : ℝ}
    (hx : x ∈ Set.Ioc (l:ℝ) (d:ℝ)) (good : ∀ j, Pass (m J t) (selected J t (e j) x)) :
    ∃ s : ℚ, jointSample J t r e l d = some s ∧ l ≤ s ∧ s ≤ d ∧
      ∀ j, Pass (m J t) (selected J t (e j) s) := by
  let E := insert l (insert d (Finset.univ.biUnion fun j => marks J t (e j)))
  obtain ⟨g,G,lo,hi,lx,xu⟩ := gaps_cover (show l ∈ E from Finset.mem_insert_self ..)
    (show d ∈ E from Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) hx.1 hx.2
  have yes (j : Fin r) : passAt J t (e j) g.2 = true := by
    rw [passAt_iff,← selected_on_gap_of G (fun z hz => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩)))
        (show x ∈ _ from ⟨lx,xu⟩) ⟨lx.trans_le xu,le_rfl⟩]
    exact good j
  let S := E.filter fun s => l ≤ s ∧ s ≤ d ∧ ∀ j, passAt J t (e j) s = true
  have ne : S.Nonempty := ⟨g.2,Finset.mem_filter.mpr
    ⟨(mem_gaps.mp G).2.1,lo.trans (mem_gaps.mp G).2.2.1.le,hi,yes⟩⟩
  obtain ⟨_,a,b,p⟩ := Finset.mem_filter.mp (S.min'_mem ne)
  exact ⟨_,dite_eq_left ne,a,b,fun j => (passAt_iff ..).mp (p j)⟩

/-- One rational test works for the whole block. Intersect the r tests
before selecting a degree by phase. Their total exceptional length is
strictly less than the logarithmic width of the search interval. -/
theorem degree_block_at {J t r k : ℕ} {α : ℝ}
    (hα : 36 ≤ α * (primeDelta J)^2) (ht : α ≤ t) (hk : |(k:ℝ)-α*T J t| ≤ 1)
    (hr : 0 < r) (room : 2*C₀*r ≤ t)
    (arith : ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      volume (bad J t e) < ENNReal.ofReal cap) :
    ∃ (e : Fin r → Fin (C J t) → ℤ) (s : ℚ), (∀ j i, -(t:ℤ) ≤ e j i ∧ e j i < t) ∧
      jointSample J t r e (2^(C₀*r)) (2^(2*C₀*r)) = some s ∧
      2^(C₀*r) ≤ s ∧ s ≤ 2^(2*C₀*r) ∧ 0 < s ∧ log (s:ℝ) ∈ Set.Icc (r*cap) (2*(r*cap)) ∧
      ∀ j : Fin r, primeSum α (log 2) (log s) (k+j.val) - log 2 ≤
        (32*log (m J t)+2)/m J t := by
  have rle : r ≤ t := (Nat.le_mul_of_pos_left r (by decide : 0 < 2*C₀)).trans room
  have pick (j : Fin r) := moment_vector (J:=J) (k:=k+j.val) hα ht (by
    push_cast
    have hj : (j.val:ℝ)+1 ≤ t := by exact_mod_cast (j.isLt.trans_le rle)
    rw [abs_le] at *
    constructor <;> linarith)
  choose e he fit using pick
  let : NeZero r := ⟨hr.ne'⟩
  have low : 0 ≤ r*cap := mul_nonneg (Nat.cast_nonneg _) cap_pos.le
  have high : 2*((r:ℝ)*cap) ≤ log (b t) := by
    rw [Mix.log_b,cap]
    have h : 2*(C₀:ℝ)*r ≤ t := by exact_mod_cast room
    linarith only [mul_le_mul_of_nonneg_right h (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have small : volume (⋃ j, bad J t (e j)) < volume (Set.Ioc (r*cap) (2*(r*cap))) := by
    refine (measure_iUnion_fintype_le volume _).trans_lt ((ENNReal.sum_lt_sum_of_nonempty
      Finset.univ_nonempty (g:=fun _ => ENNReal.ofReal cap) (fun j _ => arith (e j) (he j))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.volume_Ioc,
      show 2*((r:ℝ)*cap)-r*cap = r*cap by ring,ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  obtain ⟨u,hu,pass⟩ := Set.not_subset.mp (fun s => small.not_ge (measure_mono s))
  have ok (j : Fin r) : Pass (m J t) (selected J t (e j) (exp u)) := by
    by_contra no
    exact pass (Set.mem_iUnion.mpr ⟨j,⟨⟨by linarith [hu.1],hu.2.trans high⟩,no⟩⟩)
  have pos (n : ℕ) : 0 < (((2:ℚ)^n:ℚ) : ℝ) := by positivity
  have lc (n : ℕ) : log (((2:ℚ)^n:ℚ) : ℝ) = n*log 2 := by push_cast;rw [log_pow]
  have hits : exp u ∈ Set.Ioc (((2:ℚ)^(C₀*r):ℚ):ℝ) (((2:ℚ)^(2*C₀*r):ℚ):ℝ) := by
    rw [Set.mem_Ioc, ← log_lt_iff_lt_exp (pos _), ← le_log_iff_exp_le (pos _),lc,lc]
    push_cast
    unfold cap at hu
    constructor <;> linarith only [hu.1,hu.2]
  obtain ⟨s,output,ls,us,yes⟩ := jointSample_ok e hits ok
  have ls' := log_le_log (pos _) (Rat.cast_le.mpr ls)
  have us' := log_le_log ((pos _).trans_le (Rat.cast_le.mpr ls)) (Rat.cast_le.mpr us)
  have bound : log (s:ℝ) ∈ Set.Icc (r*cap) (2*(r*cap)) := by
    rw [lc] at ls'
    rw [lc] at us'
    push_cast at ls' us'
    unfold cap
    constructor <;> linarith only [ls',us']
  have sp : (0:ℚ) < s := lt_of_lt_of_le (by positivity) ls
  refine ⟨e,s,he,output,ls,us,sp,bound,fun j => ?_⟩
  have cost := fit j _ ⟨low.trans bound.1,bound.2.trans high⟩
  rw [exp_log (Rat.cast_pos.mpr sp)] at cost
  exact moment_pass (m_pos ..) cost (yes j)

end Disk.Binary
