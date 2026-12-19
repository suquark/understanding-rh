import RH.Analysis.PrimeCounts.PoissonWindow

/-! Evaluate the nonnegative series at a real radius on each side of one. -/

noncomputable section
open Real Finset Filter
namespace Disk

lemma mass {u d r : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hr : 1 < r) (n : ℕ) :
    ∑ i ∈ range n, win u d i * r^i ≤ exp ((r-1)*(u+d))/(r-1) := by
  have rp : 0 < r := by linarith
  have aux :
      (∑ i ∈ range n, (1-cut (u+d) i)*r^i) * (r-1) ≤ exp ((r-1)*(u+d)) := by
    have telescope (y : ℝ) (m : ℕ) :
        (∑ i ∈ range (m+1), (1-cut y i)*r^i) * (r-1) =
          (1-cut y m)*r^(m+1) - 1 + ∑ i ∈ range (m+1), atom y i * r^i := by
      induction m with
      | zero => simp [cut]; ring
      | succ m ih =>
        rw [sum_range_succ, add_mul, ih, sum_range_succ (fun i => atom y i * r^i) (m+1),
          show cut y (m+1)=cut y m+atom y (m+1) by simp only [cut,sum_range_succ]]
        ring
    have tail (m : ℕ) : (1-cut (u+d) m)*r^(m+1) ≤
        exp ((r-1)*(u+d)) - ∑ i ∈ range (m+1), atom (u+d) i * r^i := by
      have s : HasSum (atom (u+d)) 1 := by simpa using gen (u+d) 1
      apply le_of_tendsto_of_tendsto
        ((s.tendsto_sum_nat.sub_const (cut (u+d) m)).mul_const (r^(m+1)))
        ((gen (u+d) r).tendsto_sum_nat.sub_const _)
      filter_upwards [eventually_ge_atTop (m+1)] with l hl
      change ((∑ i ∈ range l, atom (u+d) i) - cut (u+d) m) * _ ≤ _
      unfold cut
      rw [← sum_Ico_eq_sub _ hl, Finset.sum_mul, ← sum_Ico_eq_sub _ hl]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr.le (mem_Ico.mp hi).1) (atom_nn (by positivity) i)
    cases n with
    | zero => simp; positivity
    | succ m => rw [telescope]; linarith [tail m]
  apply (le_div_iff₀ (by linarith : 0 < r-1)).mpr
  apply le_trans _ aux
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (sub_le_sub (cut_le hu _) le_rfl) (by positivity)

theorem two_sides {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (k : ℕ) {r : ℝ} (rp : 0 < r)
    (hr : r ≠ 1) :
    win u d k * r^k ≤ (1 + 1/|r-1|) * exp (|r-1| * d) * exp ((r-1)*u) := by
  rcases lt_or_gt_of_ne hr with h|h
  · calc
      _ ≤ cut u k * r^k := by
        gcongr
        exact sub_le_self _ (cut_nn (by positivity) _)
      _ ≤ ∑ i ∈ range (k+1), atom u i * r^i := by
        rw [cut, Finset.sum_mul]
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one rp.le h.le (Nat.le_of_lt_succ (mem_range.mp hi))) (atom_nn hu i)
      _ ≤ exp ((r-1)*u) := sum_le_hasSum _ (fun i _ => mul_nonneg (atom_nn hu _) (by positivity))
           (gen u r)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
        (by simp) (Real.one_le_exp (by positivity)))
  · calc
      _ ≤ ∑ i ∈ range (k+1), win u d i * r^i := single_le_sum
        (f:=fun i => win u d i * r^i)
        (fun i _ => mul_nonneg (win_nn hu hd i) (by positivity)) (by simp)
      _ ≤ _ := mass hu hd h _
      _ ≤ _ := by
        rw [abs_of_pos (sub_pos.mpr h),mul_add,exp_add]
        have hs : 0 < r-1 := by linarith
        apply (div_le_iff₀ hs).mpr
        field_simp
        nlinarith [mul_pos (exp_pos ((r-1)*u)) (exp_pos ((r-1)*d))]

theorem log_small {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/16) :
    -(4*g) - 24*g^2 ≤ log (1-4*g) ∧
    4*g - 24*g^2 ≤ log (1+4*g) := by
  have h (x : ℝ) (hx : 0 < x) : 1-x⁻¹ ≤ log x := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at h; linarith
  have hh := mul_le_mul_of_nonneg_right hg' (sq_nonneg g)
  constructor
  · have hp : 0 < 1-4*g := by linarith
    apply le_trans _ (h _ hp)
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul 1, inv_mul_cancel₀ hp.ne']
    nlinarith
  · have hp : 0 < 1+4*g := by positivity
    apply le_trans _ (h _ hp)
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul 1, inv_mul_cancel₀ hp.ne']
    nlinarith [pow_pos hg 3]

theorem tail_exp {α T g x : ℝ} {k : ℕ} (hg : 0 < g) (hg' : g ≤ 1/16)
    (ha : 0 < α) (hT : 0 < T) (hk : k = ⌊α*T⌋₊) (budget : 1 ≤ α*g^2)
    (far : (1+8*g)*T ≤ x ∨ x ≤ (1-8*g)*T) :
    ∃ r ∈ ({1-4*g,1+4*g} : Finset ℝ),
      α*(r-1)*x - k*log r ≤ 1-5*T-2*x := by
  have h1 : α*T-1 ≤ (k:ℝ) := by rw [hk]; linarith [Nat.lt_floor_add_one (α*T)]
  have h2 : (k:ℝ) ≤ α*T := by rw [hk]; exact Nat.floor_le (by positivity)
  obtain ⟨lm,lp⟩ := log_small hg hg'
  have bt := mul_le_mul_of_nonneg_right budget hT.le
  have gt := mul_le_mul_of_nonneg_right hg' hT.le
  have gg := mul_le_mul_of_nonneg_left hg' (show 0 ≤ α*g by positivity)
  have slope : 2 ≤ 4*α*g := by nlinarith
  rcases far with h|h
  · refine ⟨1-4*g, by simp, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left lm (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 4*g+24*g^2),
      mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr h),bt,gt,hT]
  · refine ⟨1+4*g, by simp, ?_⟩
    have lb : 0 ≤ 4*g-24*g^2 := by nlinarith
    have ub : 4*g-24*g^2 ≤ 1 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      mul_le_mul_of_nonneg_right h1 lb, ub,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*α*g+2),bt,gt,hT,
      mul_pos hg hT]

theorem tail {α T g x c : ℝ} {k : ℕ} (hg : 0 < g) (hg' : g ≤ 1/16)
    (ha : 0 < α) (hT : 0 < T) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hk : k = ⌊α*T⌋₊) (budget : 1 ≤ α*g^2)
    (big : (1+1/(4*g))*exp (4*g*(α*c)) ≤ exp (4*T-1))
    (far : (1+8*g)*T ≤ x ∨ x ≤ (1-8*g)*T) :
    win (α*x) (α*c) k ≤ exp (-T-2*x) := by
  obtain ⟨r,hr,h⟩ := tail_exp hg hg' ha hT hk budget far
  simp only [mem_insert,mem_singleton] at hr
  have rp : 0 < r := by rcases hr with e|e <;> linarith
  have ne : r ≠ 1 := by rcases hr with e|e <;> linarith
  have re : |r-1| = 4*g := by
    rcases hr with e|e
    · rw [abs_of_neg (by linarith : r-1 < 0)]; linarith
    · rw [abs_of_pos (by linarith : 0 < r-1)]; linarith
  have v := two_sides (mul_nonneg ha.le hx) (mul_nonneg ha.le hc) k rp ne
  rw [re] at v
  apply le_of_mul_le_mul_right _ (pow_pos rp k)
  apply v.trans
  apply (mul_le_mul_of_nonneg_right big (exp_pos _).le).trans
  rw [← exp_add, ← exp_log (pow_pos rp k), log_pow, ← exp_add, exp_le_exp]
  linarith

lemma total_tail {f : ℕ → ℝ} {v L : ℝ} (hf : HasSum f v) (s : Finset ℕ)
    (hL : 0 ≤ L) (le : ∀ n ∉ s, f n ≤ L / (n+2:ℝ)^2) :
    v - ∑ n ∈ s, f n ≤ L := by
  have h : HasSum (fun n => if n ∈ s then f n else 0) (∑ n ∈ s, f n) := by
    simpa using hasSum_sum_of_ne_finset_zero (s:=s) (f:=fun n => if n ∈ s then f n else 0)
      (by intro n hn; simp [hn])
  apply le_of_tendsto (hf.sub h).tendsto_sum_nat
  filter_upwards with m
  calc
    _ ≤ ∑ n ∈ range m, (L/(n+1:ℝ)-L/((n:ℝ)+1+1)) := by
      apply sum_le_sum
      intro n _
      have hh : L/(n+2:ℝ)^2 ≤ L/(n+1:ℝ)-L/((n:ℝ)+1+1) := by
        field_simp; nlinarith
      apply le_trans _ hh
      by_cases hn : n ∈ s
      · simp [hn]; positivity
      · simpa [hn] using le n hn
    _ ≤ L := by
      have he := Finset.sum_range_sub' (fun n : ℕ => L/(n+1:ℝ)) m
      push_cast at he
      rw [he]; simp; positivity

end Disk
