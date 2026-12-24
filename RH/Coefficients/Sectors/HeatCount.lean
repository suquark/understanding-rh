module
public import RH.Coefficients.Sectors.HeatSum

/-! Uniform quadratic values from the same two finite grids. -/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid

open Real Finset
noncomputable section

def f (x : ℝ) := Real.log (1 / (1 - Real.exp (-x)))

private theorem den {x : ℝ} (hx : 0 < x) : 0 < 1 - exp (-x) := by
  rw [sub_pos, exp_lt_one_iff]
  exact neg_neg_of_pos hx

private theorem f_nn (x : ℝ) (hx : 0 < x) : 0 ≤ f x :=
  log_nonneg ((one_le_div (den hx)).mpr (sub_le_self _ (exp_pos _).le))

private theorem f_down {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : f y ≤ f x :=
  log_le_log (one_div_pos.mpr (den (hx.trans_le hxy)))
    (one_div_le_one_div_of_le (den hx) (sub_le_sub_left
      (exp_le_exp.mpr (neg_le_neg hxy)) _))

private theorem f_one : 1 / 4 ≤ f 1 := by
  have h : 1 / 4 ≤ exp (-1) := by
    rw [show (-1 : ℝ) = -1/2 + -1/2 by ring, exp_add]
    nlinarith only [add_one_le_exp (-1/2)]
  unfold f
  rw [one_div (1 - exp (-1)), log_inv]
  linarith only [h, log_le_sub_one_of_pos (den (show (0 : ℝ) < 1 by norm_num))]

private theorem f_eq {x : ℝ} (hx : 0 < x) :
    f x = log (1 + 1 / (exp x - 1)) := by
  have pos : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  unfold f
  congr 1
  apply (div_eq_iff (den hx).ne').mpr
  rw [exp_neg]
  field_simp
  ring

private theorem cap {k : ℝ} (hk : 16 ≤ k) : f (1/k^2/k/2) ≤ k := by
  have kp : 0 < k := by linarith
  have h := sum_le_exp_of_nonneg kp.le 6
  norm_num [sum_range_succ, Nat.factorial] at h
  have e : 1 + 2*k^3 ≤ exp k := by
    have t : 0 ≤ k^2 - 240 := by nlinarith only [hk]
    linarith only [h,kp,pow_nonneg kp.le 2,pow_nonneg kp.le 3,pow_nonneg kp.le 4,
      mul_nonneg (pow_nonneg kp.le 3) t]
  let t := 1/k^2/k/2
  have ht : 0 < t := by unfold t; positivity
  have bot : t ≤ exp t - 1 := by linarith only [add_one_le_exp t]
  rw [f_eq ht, log_le_iff_le_exp (by have := ht.trans_le bot; positivity)]
  refine (add_le_add le_rfl (one_div_le_one_div_of_le ht bot)).trans ?_
  convert e using 1
  unfold t
  field_simp

/-- The same pair of midpoints can be counted in either order. -/
theorem midpoint_swap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y ≤ f x ↔ x ≤ f y := by
  have h (x y : ℝ) (hp : 0 < x) : y ≤ f x ↔ 1 ≤ exp (-x) + exp (-y) := by
    rw [f,le_log_iff_exp_le (one_div_pos.mpr (den hp)),le_div_iff₀ (den hp),
      ← le_div_iff₀' (exp_pos _),one_div,← exp_neg]
    constructor <;> intro <;> linarith
  rw [h x y hx,h y x hy,add_comm]

def hits (t : ℝ) (n : ℕ) (y : ℝ) :=
  ∑ i ∈ range n, if ((i:ℝ)+1/2)*t ≤ y then (1:ℝ) else 0

/-- With ties counted, a prefix ends within half a step of its height. -/
theorem midpoint_count {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (n : ℕ)
    (hn : y ≤ n*t) : |y - t * hits t n y| ≤ t/2 := by
  unfold hits
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    simp only [sum_range_zero,mul_zero,sub_zero,abs_of_nonneg hy]
    linarith
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : y ≤ (n:ℝ)*t
    · rw [ite_eq_right (by linarith),add_zero]
      exact ih h
    have full : (∑ i ∈ range n, if ((i:ℝ)+1/2)*t ≤ y then (1:ℝ) else 0) = n := by
      refine (sum_congr rfl (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
      intro i hi
      have a : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
      exact ite_eq_left (by linarith only [h,mul_le_mul_of_nonneg_right a ht.le,ht])
    rw [full]
    push_cast at hn
    split <;> rw [abs_le] <;> constructor <;> linarith

def J (s : ℝ) (n : ℕ) := s * ∑ i ∈ range n, f (((i : ℝ)+1/2)*s)

private theorem rescale {l : ℝ} (hl : 0 < l) (s : ℝ) (n : ℕ) :
    sum l s n = l^2 * J (s/l) n := by
  unfold sum J
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => value l (((i : ℝ)+1/2)*s))]
  have eq (i : ℕ) : value l (((i : ℝ)+1/2)*s) = l * f (((i : ℝ)+1/2)*(s/l)) := by
    unfold value f
    rw [neg_div, mul_div_assoc]
  simp_rw [eq]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, show s*l=l^2*(s/l) by field_simp]

private theorem base {k : ℕ} (hk : 0 < k) : 1 / 4 ≤ sum 1 (1/(k:ℝ)^2) (k^3) := by
  rw [rescale one_pos, one_pow, one_mul, div_one]
  unfold J
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have sub : k^2 ≤ k^3 := Nat.pow_le_pow_right hk (by decide)
  have small (i : ℕ) (hi : i ∈ range (k^2)) :
      1/4 ≤ f (((i:ℝ)+1/2)*(1/(k:ℝ)^2)) := by
    apply f_one.trans (f_down (by positivity) ?_)
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    have h : (i:ℝ)+1 ≤ (k:ℝ)^2 := by exact_mod_cast (mem_range.mp hi)
    linarith
  calc
    _ = 1/(k:ℝ)^2 * ∑ _ ∈ range (k^2), (1/4 : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum small).trans (sum_le_sum_of_subset_of_nonneg (range_mono sub)
        (fun _ _ _ => f_nn _ (by positivity)))) (by positivity)

private def pairs (s t : ℝ) (n m : ℕ) :=
  ∑ i ∈ range n, hits t m (f (((i:ℝ)+1/2)*s))

private theorem rows {s t : ℝ} {n m : ℕ}
    (hs : 0 < s) (ht : 0 < t) (h : f (s/2) ≤ m*t) :
    |J s n - s*t * pairs s t n m| ≤ s*n*(t/2) := by
  rw [J,pairs,mul_assoc,← mul_sub,abs_mul,abs_of_pos hs,mul_sum,← sum_sub_distrib,
    mul_assoc s (n:ℝ)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) hs.le
  refine (sum_le_sum (g:=fun _ => t/2) ?_).trans_eq (by simp)
  intro i _
  have lo : s/2 ≤ ((i:ℝ)+1/2)*s := by
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hs.le]
  exact midpoint_count ht (f_nn _ (by positivity)) m ((f_down (half_pos hs) lo).trans h)

theorem double_count {s t : ℝ} {n m : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hx : f (s/2) ≤ m*t) (hy : f (t/2) ≤ n*s) :
    |J s n - J t m| ≤ s*t*(n+m:ℝ)/2 := by
  have eq : pairs s t n m = pairs t s m n := by
    unfold pairs hits
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact if_congr (midpoint_swap (by positivity) (by positivity)) rfl rfl
  have a := rows (n:=n) hs ht hx
  have b := rows (n:=m) ht hs hy
  rw [← eq,mul_comm t s] at b
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

private theorem approx {l δ K d : ℝ} {n m : ℕ}
    (hl : 0 ≤ l) (hu : l ≤ 1) (hd : 0 < δ) (hK : 0 < K)
    (dp : 0 < d) (high : d ≤ δ) (hn : n*δ = K) (hm : m*d = K)
    (hcap : f (d/2) ≤ K) :
    |sum l d m - l^2 * sum 1 δ n| ≤ K*δ := by
  rcases hl.eq_or_lt with z | pos
  · subst l
    simp [sum,value,mul_nonneg hK.le hd.le]
  let s := d/l
  have sp : 0 < s := div_pos dp pos
  have ds : d ≤ s := le_div_iff₀ pos |>.mpr (mul_le_of_le_one_right dp.le hu)
  have a := (f_down (half_pos dp)
    (div_le_div_of_nonneg_right ds zero_le_two)).trans (hcap.trans_eq hn.symm)
  have b := (f_down (half_pos dp)
    (div_le_div_of_nonneg_right high zero_le_two)).trans (hcap.trans (hm.ge.trans
      (mul_le_mul_of_nonneg_left ds (Nat.cast_nonneg _))))
  rw [rescale pos,rescale one_pos,one_pow,one_mul,div_one,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (double_count sp hd a b) (sq_nonneg l)).trans ?_
  calc
    _ = l*(d*(n*δ)+δ*(m*d))/2 := by unfold s; field_simp; ring
    _ ≤ K*δ := by
      rw [hn,hm]
      have p := mul_le_of_le_one_left (by positivity : 0 ≤ d*K+δ*K) hu
      linarith only [p,mul_le_mul_of_nonneg_right high hK.le]

/-- Both levels of the same mesh have error at most 1/k. -/
theorem square_mesh (q k : ℕ) (hq : 0 < q) (h : q ≤ k) (hk : 16 ≤ k) :
    let δ := 1 / (k:ℝ)^2
    let n := k^3
    let C := sum 1 δ n
    1 / 4 ≤ C ∧ ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      |sum l δ n - l^2*C| ≤ 1/k ∧ |sum l (δ/q) (q*n) - l^2*C| ≤ 1/k := by
  intro δ n C
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have dp : 0 < δ := by unfold δ; positivity
  have hn : n*δ = (k:ℝ) := by unfold n δ; push_cast; field_simp
  have qp : 0 < (q:ℝ) := by positivity
  have hm : ((q*n:ℕ):ℝ)*(δ/q) = (k:ℝ) := by push_cast; rw [mul_assoc,← mul_div_assoc,← mul_div_assoc,
    mul_div_cancel_left₀ _ qp.ne',hn]
  have le : δ/q ≤ δ := div_le_self dp.le (by exact_mod_cast hq)
  have bound := cap (k:=k) (by exact_mod_cast hk)
  have fine : f (δ/q/2) ≤ k := (f_down (by positivity : 0 < δ/k/2)
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left dp.le qp
      (by exact_mod_cast h)) zero_le_two)).trans bound
  have coarse := (f_down (by positivity : 0 < δ/q/2)
    (div_le_div_of_nonneg_right le zero_le_two)).trans fine
  refine ⟨base (by omega),fun l hl hu => ?_⟩
  rw [show 1/(k:ℝ) = k*δ by unfold δ; field_simp]
  exact ⟨approx hl hu dp kp dp le_rfl hn hn coarse,
    approx hl hu dp kp (by positivity) le hn hm fine⟩

theorem square {q : ℕ} (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 1 / 4 ≤ C ∧
      ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
        |sum l δ n - l^2*C| ≤ ε ∧ |sum l (δ/q) (q*n) - l^2*C| ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max 16 (q:ℝ)) (1/ε))
  obtain ⟨big,small⟩ := max_lt_iff.mp hk
  obtain ⟨big,wide⟩ := max_lt_iff.mp big
  have kp : 0 < (k:ℝ) := by linarith
  have close : 1/(k:ℝ) ≤ ε := (div_le_iff₀ kp).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ he).mp small |>.le)
  obtain ⟨lo, both⟩ := square_mesh q k hq (by exact_mod_cast wide.le) (by exact_mod_cast big.le)
  refine ⟨1 / (k:ℝ)^2, by positivity, k^3, pow_pos (by exact_mod_cast kp) 3, _, lo, ?_⟩
  intro l hl hu
  exact ⟨(both l hl hu).1.trans close, (both l hl hu).2.trans close⟩

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid
