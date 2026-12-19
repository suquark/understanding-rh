module

public import RH.Tensor.Crossing.Counts
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Choose r=(1+1/m)⁻². Bernoulli's inequality gives
∑ r^(i*a) ≤ (i+m)²/(i*(i+2m)). The finite product telescopes to at
most the central binomial coefficient. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Real Finset

private lemma box_bound (B : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (population B:ℝ) * r^B ≤
      ∏ i : Fin B, ∑ a : Fin (B+1), (r^(i.val+1))^a.val := by
  let cut (s : ↥(states B)) : Box B := fun i =>
    ⟨s.val i, Nat.lt_succ_of_le ((count_le _ _).trans (mem_states_nat.mp s.property))⟩
  have back (s : ↥(states B)) : unpack (cut s) = s.val := by
    ext i
    by_cases h : i < B
    · exact unpack_fin (cut s) ⟨i,h⟩
    · exact (dite_eq_right h).trans
        (Finsupp.notMem_support_iff.mp (fun a => h ((support_lt a).trans_le
          (mem_states_nat.mp s.property)))).symm
  have inj : Function.Injective cut := fun s t e => Subtype.ext (by rw [← back s,← back t,e])
  let f (x : Box B) := ∏ i : Fin B, (r^(i.val+1))^(x i).val
  rw [Fintype.prod_sum]
  change _ ≤ ∑ x : Box B, f x
  calc
    _ = ∑ _ : ↥(states B), r^B := by simp [population]
    _ ≤ ∑ s : ↥(states B), f (cut s) := by
      refine sum_le_sum fun s _ => ?_
      have h := mem_states_nat.mp s.property
      have eq : f (cut s) = r^(weight s.val) := by
        simp only [f, cut, ← pow_mul, prod_pow_eq_pow_sum, weight_eq h]
      rw [eq]
      exact pow_le_pow_of_le_one hr.le hr1 h
    _ ≤ _ := by
      rw [← sum_image inj.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
        prod_nonneg fun _ _ => by positivity)

private def ratio (m i : ℕ) : ℝ :=
  (↑(i+m+1:ℕ):ℝ)^2 / ((↑(i+1:ℕ):ℝ) * ↑(i+m+m+1:ℕ))

private lemma geometric (i m B : ℕ) (hm : 0 < m) :
    let r := ((1 + 1/(m:ℝ))⁻¹)^2
    ∑ a : Fin (B+1), (r^(i+1))^a.val ≤ ratio m i := by
  intro r
  let x := r^(i+1)
  have h : x ≤ ((m:ℝ)/↑(i+m+1:ℕ))^2 := by
    have d : ( (↑(i+m+1:ℕ):ℝ)/(m:ℝ)) ≤ (1 + 1/(m:ℝ))^(i+1) := by
      refine le_trans ?_ (one_add_mul_le_pow ((by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) _)
      push_cast
      apply le_of_eq
      field_simp
      ring
    unfold x r
    rw [← pow_mul, mul_comm 2, pow_mul,inv_pow,← one_div]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp d
  let S := ∑ a : Fin (B+1), x^a.val
  have pos : 0 ≤ x := pow_nonneg (sq_nonneg _) _
  have finite : S*(1-x) ≤ 1 := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun a => x^a), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg pos _)
  unfold ratio
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = S*(1-((m:ℝ)/↑(i+m+1:ℕ))^2) * (↑(i+m+1:ℕ):ℝ)^2 := by
      change S * _ = _
      push_cast
      field_simp
      ring
    _ ≤ 1 * (↑(i+m+1:ℕ):ℝ)^2 := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ finite) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (sum_nonneg fun _ _ => pow_nonneg pos _)
    _ = _ := one_mul _

private lemma telescope (B m : ℕ) :
    (∏ i ∈ range B, ratio m i) * (B.factorial:ℝ) * ((B+m+m).factorial:ℝ) =
      ((m+m).choose m:ℝ) * ((B+m).factorial:ℝ)^2 := by
  induction B with
  | zero =>
    simp only [range_zero,prod_empty,Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,
      sq,← mul_assoc]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m m).symm
  | succ B ih =>
    rw [prod_range_succ, Nat.succ_add, Nat.succ_add, Nat.factorial_succ,
      Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    calc
      _ = ((∏ i ∈ range B, ratio m i) * (B.factorial:ℝ) * ((B+m+m).factorial:ℝ)) *
          ((B:ℝ)+m+1)^2 := by
        unfold ratio
        push_cast
        field_simp
      _ = _ := by rw [ih]; ring

private lemma product_bound (B m : ℕ) : (∏ i ∈ range B, ratio m i) ≤ (2:ℝ)^(m+m) := by
  have convex : (B+m).factorial^2 ≤ B.factorial * (B+m+m).factorial := calc
    _ = B.factorial * ((B+1).ascFactorial m * (B+m).factorial) := by
      rw [← mul_assoc, Nat.factorial_mul_ascFactorial,sq]
    _ ≤ B.factorial * ((B+m+1).ascFactorial m * (B+m).factorial) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.ascFactorial_le _ (by omega)))
    _ = _ := by rw [mul_comm _ (B+m).factorial, Nat.factorial_mul_ascFactorial]
  have pos : (0:ℝ) < (B.factorial:ℝ) * ((B+m+m).factorial:ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos B) (Nat.factorial_pos (B+m+m))
  apply le_of_mul_le_mul_right _ pos
  rw [← mul_assoc, telescope]
  exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow (m+m) m) (by exact_mod_cast convex)
    (sq_nonneg _) (by positivity)

theorem finite_weight_bound (B m : ℕ) (hm : 0 < m) :
    (population B:ℝ) * (((1 + 1/(m:ℝ))⁻¹)^2)^B ≤ (2:ℝ)^(m+m) := by
  have h : 1 ≤ 1 + 1/(m:ℝ) := le_add_of_nonneg_right (by positivity)
  refine (box_bound _ (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))).trans ?_
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by positivity)
    (fun i _ => geometric (i : Fin B).val m B hm)).trans ?_
  rw [Fin.prod_univ_eq_prod_range (ratio m)]
  exact product_bound B m

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! A triple (k,d,e) tests the population at d·r², multiplied by
e·r²+1, against the (k+1)st power of the population at r².
Use e=0 for inputs and e=d for the two channel bounds. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Real

abbrev Request := ℕ × ℕ × ℕ

def nextFactor (jobs : List Request) (r : ℕ) : Option Request :=
  let u := count (r^2)
  jobs.find? fun q => decide
    (u^(q.1+1) < count (q.2.1*r^2) * (q.2.2*r^2+1))

/-- Check radii in order. A failure at r on request k certifies
progress at the next endpoint k*r. -/
def pickSize (jobs : List Request) (lo r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => match (List.range (r-lo)).find? (fun i => (nextFactor jobs (lo+i)).isNone) with
    | some i => lo+i
    | none => match nextFactor jobs r with
      | none => r
      | some q => pickSize jobs (r+1) (q.1*r) n

noncomputable section
private def mass (r : ℕ) := logb 2 (population (r^2))

private lemma pack_log (B n q : ℕ) (h : q^2*B ≤ n) :
    q * logb 2 (population B) ≤ logb 2 (population n) := by
  have hp := pop_pos B
  have bound : (population B:ℝ)^q ≤ (population n:ℝ) := by
    exact_mod_cast (population_pack q B).trans (pop_mono h)
  simpa only [logb_pow] using logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) bound

private lemma mass_min (r : ℕ) : (r:ℝ) ≤ mass r := by
  have e : population 1 = 2 := by decide
  simpa only [mass,e,Nat.cast_ofNat,logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one]
    using pack_log 1 (r^2) r (by rw [mul_one])

private lemma mass_max {r : ℕ} (hr : 0 < r) : mass r ≤ 6*r := by
  have hp := pop_pos (r^2)
  have h := log_le_log (by positivity) (finite_weight_bound (r^2) r hr)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_inv, log_pow] at h
  push_cast at h
  have small : (r:ℝ)^2 * log (1 + 1/(r:ℝ)) ≤ r := calc
    _ ≤ (r:ℝ)^2 * (1/(r:ℝ)) := mul_le_mul_of_nonneg_left (by
      simpa using log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1/(r:ℝ))) (sq_nonneg _)
    _ = r := by field_simp
  rw [mass,logb,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [h,small,mul_le_mul_of_nonneg_left
    (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) r)]

/-- The factor r²+1 covers the additional degree on a channel.
A failed test raises score(r)/r by more than 1/(2w). -/
private def score (r : ℕ) :=
  logb 2 ((population (r^2):ℝ) / ↑(r^2+1:ℕ))

private lemma correction {r k : ℕ} (hr : 4 ≤ r) (hk : 0 < k) :
    ((k*r)^2+1)^2 ≤ (r^2+1)^(k+1) := by
  have small : k ≤ 2^(k-1) := by have := Nat.lt_two_pow_self (n:=k-1); omega
  have grow : k^4 ≤ (r^2+1)^(k-1) := calc
    _ ≤ (2^(k-1))^4 := Nat.pow_le_pow_left small _
    _ = (2^4)^(k-1) := by rw [← pow_mul,mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (by nlinarith) _
  calc
    _ ≤ (k^2 * (r^2+1))^2 := Nat.pow_le_pow_left (by rw [mul_pow,mul_add,mul_one];nlinarith) _
    _ = k^4 * (r^2+1)^2 := by ring
    _ ≤ _ := by
      refine (Nat.mul_le_mul_right ((r^2+1)^2) grow).trans_eq ?_
      rw [← pow_add,show k-1+2 = k+1 by omega]

private def valid (jobs : List Request) (w : ℕ) :=
  ∀ q ∈ jobs, 0 < q.1 ∧ q.1 ≤ w ∧ q.2.1 ≤ q.1^2 ∧ q.2.2 ≤ q.1^2

variable {jobs : List Request} {w : ℕ}

private lemma gain {r : ℕ} {q : Request} (hr : 4 ≤ r)
    (good : valid jobs w) (e : nextFactor jobs r = some q) :
    r ≤ q.1*r ∧ q.1 ≤ w ∧ (q.1+1:ℝ)*score r < score (q.1*r) := by
  rcases q with ⟨k,t,u⟩
  unfold nextFactor at e
  obtain ⟨hk,kw,ht,hu⟩ := good _ (List.mem_of_find?_eq_some e)
  have found := List.find?_some e
  simp only [count_eq,decide_eq_true_eq] at found
  have h : population (r^2)^(k+1) < population ((k*r)^2) * ((k*r)^2+1) := by
    rw [mul_pow]
    exact found.trans_le (Nat.mul_le_mul (pop_mono (Nat.mul_le_mul_right _ ht))
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ hu)))
  refine ⟨Nat.le_mul_of_pos_left _ hk,kw,?_⟩
  have hp := pop_pos (r^2)
  have cmp : population (r^2)^(k+1) * ((k*r)^2+1) <
      population ((k*r)^2) * (r^2+1)^(k+1) := by
    refine (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)).trans_le ?_
    rw [mul_assoc, ← sq]
    exact Nat.mul_le_mul_left _ (correction hr hk)
  unfold score
  rw [← Nat.cast_add_one, ← logb_pow]
  apply logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity)
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast cmp

private lemma pick_ok (good : valid jobs w) (n lo r : ℕ) (hl : 1 ≤ lo) (hr : 4 ≤ r)
    (low : (r:ℝ) ≤ 2*score r) (budget : 12*(w:ℝ) < 2*w*score r/r + n) :
    1 ≤ pickSize jobs lo r n ∧ nextFactor jobs (pickSize jobs lo r n) = none := by
  induction n generalizing lo r with
  | zero =>
    have le : score r ≤ mass r := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by have := pop_pos (r^2);positivity)
      (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos (r^2)))
    have hi := le.trans (mass_max (by omega : 0 < r))
    rw [Nat.cast_zero,add_zero,lt_div_iff₀ (by positivity)] at budget
    linarith only [budget,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) w)]
  | succ j ih =>
    rw [pickSize]
    cases h : (List.range (r-lo)).find? (fun i => (nextFactor jobs (lo+i)).isNone)
    case some i =>
      have z := List.find?_some h
      exact ⟨by dsimp;omega, Option.isNone_iff_eq_none.mp z⟩
    cases e : nextFactor jobs r with
    | none => exact ⟨(by omega : 1 ≤ r),e⟩
    | some q =>
      let k := q.1
      obtain ⟨le,kw,better⟩ := gain hr good e
      have wk : (k:ℝ) ≤ w := by exact_mod_cast kw
      have pos : 0 < r := by omega
      have kp : 0 < k := Nat.pos_of_mul_pos_right (pos.trans_le le)
      have next : (↑(k*r : ℕ):ℝ) ≤ 2*score (k*r) := by
        rw [Nat.cast_mul]
        linarith only [low,better,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg k),
          Nat.cast_nonneg (α:=ℝ) r]
      have add : 2*w*score r/r + 1 < 2*w*score (k*r)/(↑(k*r:ℕ):ℝ) := by
        rw [Nat.cast_mul]
        field_simp
        linarith only [mul_lt_mul_of_pos_left better (show 0 < (w:ℝ) by
          exact_mod_cast kp.trans_le kw),mul_le_mul_of_nonneg_left low (Nat.cast_nonneg w),
          mul_le_mul_of_nonneg_right wk (Nat.cast_nonneg r)]
      exact ih (r+1) _ (by omega) (hr.trans le) next
        (by rw [Nat.cast_succ] at budget; linarith only [budget,add])

/-- The fuel bounds blocks of consecutive radii.
Each endpoint certifies progress to the next block if no radius succeeded. -/
def commonSize (jobs : List Request) (w : ℕ) := pickSize jobs 1 4 (12*w+1)

private lemma commonSize_ok (good : valid jobs w) :
    1 ≤ commonSize jobs w ∧ nextFactor jobs (commonSize jobs w) = none := by
  have h : 2 ≤ score 4 := by
    have cmp : 2^2 * (4^2+1) ≤ population (4^2) := by
      refine le_trans ?_ (population_pack 2 4)
      rw [← count_eq]
      norm_num [count,counts,Nat.fold_succ,Nat.fold_zero,Array.getElem?_push]
    have a : (2:ℝ)^2 ≤ (population (4^2):ℝ) / ↑(4^2+1:ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast cmp
    simpa only [score,logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),Nat.cast_ofNat,mul_one]
      using logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) a
  apply pick_ok good _ _ _ le_rfl le_rfl (by push_cast;linarith only [h])
  have pos : 0 ≤ 2*(w:ℝ)*score 4/4 := by
    have : 0 ≤ score 4 := by linarith
    positivity
  push_cast
  linarith only [pos]

private lemma height {r k t u : ℕ} (stop : nextFactor jobs r = none)
    (mem : (k,t,u) ∈ jobs) :
    logb 2 (population (t*r^2) * (u*r^2+1) : ℕ) ≤ (k+1:ℝ)*mass r := by
  unfold nextFactor at stop
  have h := List.find?_eq_none.mp stop _ mem
  simp only [count_eq,decide_eq_true_eq,not_lt] at h
  have hp := pop_pos (t*r^2)
  have a := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)< ↑(population (t*r^2) * (u*r^2+1) : ℕ)) (by exact_mod_cast h :
      (↑(population (t*r^2) * (u*r^2+1) : ℕ) : ℝ) ≤ (population (r^2):ℝ)^(k+1))
  simpa only [mass,logb_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul] using a

/-- Keep the two cuts as even as their individual limits permit. -/
def first (a b c d : ℕ) : ℕ :=
  let s := a^2+b^2
  min (c^2) (max s (2*s-d^2))

def tasks (a b c d : ℕ) : List Request :=
  let p := first a b c d
  let m := 2*(a^2+b^2)-p
  [(a,a^2,0),(b,b^2,0),(c,p,p),(d,m,m)]

def cutoffs (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let r := commonSize (tasks a b c d) (max (max a b) (max c d))
  let p := first a b c d
  (a^2*r^2,b^2*r^2,p*r^2,(2*(a^2+b^2)-p)*r^2)

/-- A simultaneous one-sided bound at the four requested sizes.
The two input logarithms are also bounded from above since they enter
the charge on both sides of the comparison. -/
theorem finite_dimensions (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (he : 2*(a^2+b^2) ≤ c^2+d^2) :
    let (H,E,P,M) := cutoffs a b c d
    ∃ L : ℝ, 1 ≤ L ∧ P+M=2*(H+E) ∧
      (a:ℝ)*L ≤ Real.logb 2 (population H) ∧ (b:ℝ)*L ≤ Real.logb 2 (population E) ∧
      Real.logb 2 (population H) ≤ (a+1:ℝ)*L ∧ Real.logb 2 (population E) ≤ (b+1:ℝ)*L ∧
      Real.logb 2 (population P * (P+1) : ℕ) ≤ (c+1:ℝ)*L ∧
      Real.logb 2 (population M * (M+1) : ℕ) ≤ (d+1:ℝ)*L := by
  let w := max (max a b) (max c d)
  let p := first a b c d
  let m := 2*(a^2+b^2)-p
  have pc : p ≤ c^2 := min_le_left _ _
  have md : m ≤ d^2 := by unfold m p first;dsimp;omega
  have valid' : valid (tasks a b c d) w := by
    simp only [valid,tasks,List.mem_cons,List.not_mem_nil,or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> dsimp [w] <;> omega
  obtain ⟨hr,stop⟩ := commonSize_ok valid'
  let r := commonSize (tasks a b c d) w
  have hL : 1 ≤ mass r := (show (1:ℝ) ≤ r by exact_mod_cast hr).trans (mass_min _)
  have hpm : p+m = 2*(a^2+b^2) := by unfold m p first;dsimp;omega
  have size : p*r^2+m*r^2 = 2*(a^2*r^2+b^2*r^2) := by rw [← add_mul,hpm];ring
  refine ⟨mass r,hL,size,pack_log _ _ _ le_rfl,pack_log _ _ _ le_rfl,?_,?_,?_,?_⟩
  · simpa only [zero_mul,zero_add,mul_one] using
      height stop (k:=a) (t:=a^2) (u:=0) (by simp [tasks])
  · simpa only [zero_mul,zero_add,mul_one] using
      height stop (k:=b) (t:=b^2) (u:=0) (by simp [tasks])
  · exact height stop (k:=c) (t:=p) (u:=p) (by simp [tasks,p])
  · exact height stop (k:=d) (t:=m) (u:=m) (by simp [tasks,p,m])

end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
