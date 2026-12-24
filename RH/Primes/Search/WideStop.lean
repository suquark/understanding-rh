import RH.Primes.Search.WideSound
import RH.Analysis.Windows.RationalSmooth
import RH.Analysis.Windows.ChebotarevProof

/-! For fixed input every cell scales by a common power of two.
Use the prime interval theorem only at the finitely many fixed ratios. -/
open Finset Filter Real Disk.Binary
open scoped Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private ChebAux.segment ChebAux.mem_segment ChebAux.interval from RH.Analysis.Windows.ChebotarevProof

namespace RampWindow.Wide

private lemma eventually_cell {a n : ℕ} (hn : 0 < n) (ha : 2*n ≤ a) :
    ∀ᶠ d : ℕ in atTop, checkCell n (d*a) (d*(a+1)) = true := by
  have ap := Nat.cast_pos (α:=ℝ) |>.mpr (by omega : 0 < a)
  have np := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have rate : keep n * ((a:ℝ)+1) ≤ (1-1/(2*(n:ℝ)))*a := by
    have size : 2*(n:ℝ) ≤ a := by exact_mod_cast ha
    unfold keep
    field_simp
    linarith only [size]
  have aux := ChebAux.interval analytic_dLog (by decide) ap (lt_add_one _)
    (sub_lt_self (1:ℝ) (show 0 < 1/(2*(n:ℝ)) by positivity))
  have near : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono fun d hd => show 0 < 1/(d:ℝ) from one_div_pos.mpr (Nat.cast_pos.mpr hd)⟩
  filter_upwards [near.eventually aux,eventually_gt_atTop 0] with d good pos
  have dp := Nat.cast_pos (α:=ℝ) |>.mpr pos
  have endpts : ChebAux.segment (1/d) (a+1) \ ChebAux.segment (1/d) a =
      block (d*a) (d*(a+1)) := by
    ext p
    erw [Finset.mem_sdiff,ChebAux.mem_segment (by positivity),ChebAux.mem_segment (by positivity),
      not_le,mem_block,and_comm,one_div,inv_mul_eq_div,lt_div_iff₀' dp,div_le_iff₀' dp]
    norm_cast
  rw [endpts] at good
  simp only [Nat.cast_one,one_mul] at good
  have le : 0 ≤ log ((a:ℝ)+1) - log a := sub_nonneg.mpr (log_le_log ap (le_add_of_nonneg_right zero_le_one))
  have da : 0 < d*a := Nat.mul_pos pos (by omega)
  apply (checkCell_iff hn da (Nat.mul_pos pos (Nat.succ_pos a))).mpr
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add_one,log_mul dp.ne' (by positivity),
    log_mul dp.ne' ap.ne',add_sub_add_left_eq_sub]
  calc
    _ = keep n * ((a:ℝ)+1) * (log ((a:ℝ)+1) - log a) * d := by ring
    _ ≤ (1-1/(2*(n:ℝ)))*a * (log ((a:ℝ)+1) - log a) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate le) dp.le
    _ = (1-1/(2*(n:ℝ)))*(log ((a:ℝ)+1) - log a) * (d*a) := by ring
    _ ≤ (∑ p ∈ block (d*a) (d*(a+1)), dLog p) * (d*a : ℝ) :=
      mul_le_mul_of_nonneg_right good (by positivity)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      have pp := Nat.cast_pos (α:=ℝ) |>.mpr p.prop.pos
      have lo : (d:ℝ)*a ≤ p.val := by exact_mod_cast (mem_block.mp hp).1.le
      apply (mul_le_mul_of_nonneg_left lo (dLog_pos p).le).trans
      rw [dLog]
      field_simp
      linarith only [log_natCast_nonneg p.val]

variable (J t : ℕ)

theorem stops : ∀ᶠ H in atTop, test J t H = true := by
  have far : Tendsto (unit J t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp
      (tendsto_sub_atTop_nat _)
  have hi (i : ℕ) : Tendsto (fun H => unit J t H * 2^i) atTop atTop :=
    tendsto_atTop_mono (fun H => Nat.le_mul_of_pos_right _ (by positivity)) far
  have all := (eventually_all_finset (range (depth J t))).mpr fun i _ =>
    (eventually_all_finset (range (M J t))).mpr fun j _ =>
      (hi i).eventually (eventually_cell (m_pos J t) ((M_large J t).trans (Nat.le_add_right _ j)))
  simpa only [test_iff,mem_range] using all

theorem succeeds : ∃ k : ℕ, test J t (20*J*t+k) = true := by
  obtain ⟨k,h⟩ := eventually_atTop.mp (stops J t)
  exact ⟨k,h _ (Nat.le_add_left ..)⟩

def spacing : ℕ := 20*J*t + Nat.find (succeeds J t)

theorem spacing_spec :
    20*J*t ≤ spacing J t ∧ Passed J t (spacing J t) ∧
      ∀ H, 20*J*t ≤ H → test J t H = true → spacing J t ≤ H := by
  refine ⟨Nat.le_add_right ..,sound (Nat.find_spec (succeeds J t)),?_⟩
  intro H hH ok
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hH
  exact Nat.add_le_add_left (Nat.find_min' (succeeds J t) ok) _

end RampWindow.Wide
