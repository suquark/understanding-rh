import RH.IntegerTest.Assembly.ResolveLength

namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Clock.Upgrade Real

/-! The correction program runs before a window or seed is known.
For its correctness proof only, we may put M=m. That choice is within
the admissible range, even when the list of interval tables is empty. -/
set_option exponentiation.threshold 512 in
private theorem range {m B : ℕ} (hq : q ≤ B) (many : B^500 ≤ m)
    (bits : Nat.log 2 m + 1 ≤ B) :
    1000*(q:ℝ) ≤ (m:ℝ) ∧ (m:ℝ) ≤ exp B := by
  have big : 1000 ≤ B := le_trans (by decide : 1000 ≤ q) hq
  have lo : 1000*q ≤ m := calc
    _ ≤ B * B := Nat.mul_le_mul big hq
    _ = B^2 := (sq B).symm
    _ ≤ B^500 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ m := many
  have mt : 0 < (m:ℝ) := by
    have h : 0 < m := lt_of_lt_of_le (by decide : 0 < 1000*q) lo
    exact_mod_cast h
  refine ⟨by exact_mod_cast lo,(log_le_iff_le_exp mt).mp ?_⟩
  have h : (m:ℝ) < 2^B := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) bits)
  have low := log_le_log mt h.le
  rw [log_pow] at low
  exact low.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

set_option exponentiation.threshold 512 in
private theorem clock_scale {b m j F e : ℕ} (hb : 2 ≤ b) (hm : m = b ^ j)
    (room : logCut F j e 500 ≤ b) (hj : b ≤ m) (large : q ≤ F) (ne : e ≠ 0) :
    let B := F * (Nat.log 2 m + 1)^e
    q ≤ B ∧ B^500 ≤ m ∧ 1000*(q:ℝ) ≤ (m:ℝ) ∧ (m:ℝ) ≤ exp B := by
  intro B
  have many : B^500 ≤ m := (logCut_ok hb hm room).trans hj
  have lower : q ≤ B := large.trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos (Nat.log 2 m)) e))
  have bits : Nat.log 2 m + 1 ≤ B := (Nat.le_self_pow ne _).trans
    (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < q) large))
  exact ⟨lower,many,range lower many bits⟩

set_option exponentiation.threshold 512 in
theorem preflight {j : ℕ} (hj : 100000 ≤ j) (A : ℕ) :
    let m := length j A
    let B := clockWidth q m
    q ≤ B ∧ B^500 ≤ m ∧ 1000*(q:ℝ) ≤ (m:ℝ) ∧ (m:ℝ) ≤ exp B := by
  intro m B
  have hb : 2 ≤ base j A := (Grid.scale_ready j A).1
  let F := 10000 + q + 43 + 2*1 + 200002 + 1
  have room : logCut F j 200003 500 ≤ base j A := clock_space ..
  have hm : base j A ≤ m := by
    have h := Nat.pow_le_pow_right (by omega : 0 < base j A) (by omega : 1 ≤ j)
    rw [pow_one] at h
    exact h
  dsimp only [B,clockWidth,jobWidth]
  exact clock_scale (m:=m) (j:=j) (F:=F) (e:=200002+1) hb rfl room hm
    (by unfold F; omega) (Nat.succ_ne_zero _)

noncomputable def stage {j : ℕ} (hj : 100000 ≤ j) (A : ℕ) : Clock.Params :=
  let h := preflight hj A
  ⟨q,length j A,length j A,clockWidth q (length j A),by decide,h.1,h.2.1,h.2.2.1,h.2.2.2,h.2.2.2⟩

end ResidueGrowth.Ordinary
