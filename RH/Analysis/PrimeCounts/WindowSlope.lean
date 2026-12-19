import RH.Analysis.PrimeCounts.PoissonWindow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Real Finset
noncomputable section
namespace Disk

lemma maximum {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : atom x k ≤ atom k k := by
  have kp : 0 < (k:ℝ) := by positivity
  have t : x/k ≤ exp (x/k-1) := by linarith [add_one_le_exp (x/k-1)]
  have ht := pow_le_pow_left₀ (by positivity) t k
  rw [div_pow, ← Real.exp_nat_mul, show (k:ℝ)*(x/k-1)=x-k by field_simp] at ht
  rw [div_le_iff₀ (by positivity)] at ht
  unfold atom
  calc
    _ ≤ exp (-x)*(exp (x-k)*k^k/(k.factorial:ℝ)) := by gcongr
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, ← mul_div_assoc,
                   show -x+(x-k) = -(k:ℝ) by ring]

lemma near_peak {k N j : ℕ} (hk : 0 < k) (hj : j ≤ N) (hn : 2*N^2 ≤ k) :
    atom k k / 2 ≤ atom k (k-j) := by
  have kp : 0 < (k:ℝ) := by positivity
  have kn : N ≤ k := by nlinarith
  have low (i : ℕ) (hi : i ≤ N) :
      (1-(i:ℝ)*N/k)*atom k k ≤ atom k (k-i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le : i < k := by omega
      have h : atom k (k-(i+1)) = (1-(i:ℝ)/k) * atom k (k-i) := by
        let r := k-(i+1)
        rw [show 1-(i:ℝ)/k = ((r+1:ℕ):ℝ)/k by
              rw [show r+1=k-i by unfold r;omega, Nat.cast_sub le.le]; field_simp,
            show k-i=r+1 by unfold r;omega]
        change atom k r = _
        unfold atom
        rw [Nat.factorial_succ,pow_succ]
        push_cast
        field_simp
      rw [h]
      have ik : (i:ℝ) < k := by exact_mod_cast le
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega))
        (sub_nonneg.mpr ((div_le_one kp).mpr ik.le)))
      rw [← mul_assoc, Nat.cast_succ]
      apply mul_le_mul_of_nonneg_right _ (atom_nn kp.le _)
      have ni : (i:ℝ) ≤ N := by exact_mod_cast (show i ≤ N by omega)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right ni kp.le,show 0 ≤ (i:ℝ)^2*N by positivity]
  apply le_trans _ (low j hj)
  have nk : 2*(N:ℝ)^2 ≤ k := by exact_mod_cast hn
  have jn : (j:ℝ) ≤ N := by exact_mod_cast hj
  have h : (j:ℝ)*N/k ≤ 1/2 := by rw [div_le_iff₀ kp]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (atom_nn kp.le k)]

theorem flat {k N : ℕ} {α : ℝ} (ha : 0 < α) (hn : 4*α ≤ N) (hk : 2*N^2 ≤ k)
    {x : ℝ} (hx : 0 ≤ x) : α*atom x k ≤ 1/2 := by
  have np : 0 < N := by exact_mod_cast (by linarith : (0:ℝ) < N)
  have kp : 0 < k := by nlinarith
  have kn : N ≤ k := by nlinarith
  have sum : ∑ j ∈ Ico (k-N) k, atom x k / 2 ≤ 1 := by
    apply le_trans _ (cut_le (Nat.cast_nonneg k) k)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=Ico (k-N) k)
      (t:=range (k+1)) (f:=atom k) (fun i hi => mem_range.mpr (by
        have := (mem_Ico.mp hi).2; omega)) (fun i _ _ => atom_nn (Nat.cast_nonneg _) _))
    apply sum_le_sum
    intro i hi
    have := mem_Ico.mp hi
    have h := near_peak (N:=N) (j:=k-i) kp (by omega) hk
    rw [show k-(k-i)=i by omega] at h
    linarith [maximum kp hx]
  rw [sum_const, Nat.card_Ico, show k-(k-N)=N by omega, nsmul_eq_mul] at sum
  nlinarith [mul_le_mul_of_nonneg_right hn (atom_nn hx k)]

lemma cut_deriv (x : ℝ) (k : ℕ) :
    HasDerivAt (fun z => cut z k) (-atom x k) x := by
  induction k with
  | zero =>
    simpa [cut,atom] using (hasDerivAt_id' x).neg.exp
  | succ n ih =>
    have e : HasDerivAt (fun z => atom z (n+1)) (atom x n - atom x (n+1)) x := by
      convert (hasDerivAt_id' x).neg.exp.mul
        (((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial:ℝ)) using 1
      · rfl
      simp only [atom,Nat.factorial_succ, Pi.neg_apply, Pi.pow_apply,Nat.succ_sub_one]
      push_cast
      field_simp
      ring
    simpa only [cut, sum_range_succ,show -atom x n + (atom x n-atom x (n+1)) =
       -atom x (n+1) by ring] using ih.fun_add e

def left (α T : ℝ) (k : ℕ) (x : ℝ) := cut (α*max (T+x) 0) k
def profile (α T c : ℝ) (k : ℕ) (x : ℝ) := left α T k x - left α T k (x+c)

lemma left_lip {k N : ℕ} {α : ℝ} (T : ℝ) (ha : 0 < α) (hn : 4*α ≤ N) (hk : 2*N^2 ≤ k)
    (x y : ℝ) : |left α T k x - left α T k y| ≤ 1/2*|x-y| := by
  have h (z : ℝ) : HasDerivAt (fun r => cut (α*r) k) (-atom (α*z) k * α) z :=
    (cut_deriv (α*z) k).comp z (by simpa using (hasDerivAt_id' z).const_mul α)
  have b (z : ℝ) (hz : z ∈ Set.Ici (0:ℝ)) : ‖-atom (α*z) k * α‖ ≤ 1/2 := by
    have hz' := mul_nonneg ha.le (Set.mem_Ici.mp hz)
    rw [norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (atom_nn hz' _),
      abs_of_pos ha,mul_comm]
    exact flat ha hn hk hz'
  have h1 := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun r => cut (α*r) k) (f':=fun z => -atom (α*z) k * α)
    (fun z _ => (h z).hasDerivWithinAt) b (Set.mem_Ici.mpr (le_max_right (T+y) 0))
    (Set.mem_Ici.mpr (le_max_right (T+x) 0))
  simp only [Real.norm_eq_abs] at h1
  have z := abs_max_sub_max_le_abs (T+x) (T+y) 0
  rw [add_sub_add_left_eq_sub] at z
  exact h1.trans (mul_le_mul_of_nonneg_left z (by norm_num))

theorem profile_lip {k N : ℕ} {α : ℝ} (T c : ℝ) (ha : 0 < α) (hn : 4*α ≤ N)
    (hk : 2*N^2 ≤ k) (x y : ℝ) : profile α T c k x ≤ profile α T c k y + |x-y| := by
  have e := (abs_le.mp (left_lip T ha hn hk x y)).2
  have f := (abs_le.mp (left_lip T ha hn hk (x+c) (y+c))).1
  rw [add_sub_add_right_eq_sub] at f
  unfold profile; linarith
end Disk
