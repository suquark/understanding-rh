import RH.IntegerTest.LogBounds.GrowthCap
import RH.Bounds.Levels.GrowthReady

/-! The weak inequality used at the analytic endpoint is equivalent to
a universal family of Boolean tests of three natural numbers. At a fixed
precision no test seeks the first successful unbounded witness. -/
namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Ordinary

def cutoff (J A n : ℕ) : Bool :=
  let b := base J A
  let m := b^J
  decide (∀ i ∈ inputs A b m (start J A),
    result A q i ∈ stationsFor A q b m i.1 ∧ (amount A q i).le (cap q b m n) = true)

def finiteAt (u v n : ℕ) := cutoff (100000+u) (v+1) n

theorem plain_ready : Ready q base := fun j _ A _ => scale_ready j A

/-- Soundness uses every precision at the same minimizing station. -/
theorem below_at_every_precision
    (tests : ∀ u v n, finiteAt u v n = true) : Small q base := by
  intro j hj A ha b m H test L I coded
  obtain ⟨i,mem,hh,hi,_⟩ := every (by decide : 1 < q)
    (show b = q ^ start j A from rfl) test coded
  have row : ∀ n, result A q i ∈ stationsFor A q b m i.1 ∧
      (amount A q i).le (cap q b m n) = true := by
    intro n
    have h := tests (j - 100000) (A-1) n
    rw [finiteAt, Nat.add_sub_of_le hj, Nat.sub_add_cancel ha,cutoff] at h
    exact (of_decide_eq_true h) i mem
  have mb : b ≤ m := by
    have hb := (scale_ready j A).1
    simpa only [m,pow_one] using
      Nat.pow_le_pow_right (show 0 < b from lt_of_lt_of_le (by decide) hb) (by omega : 1 ≤ j)
  have mp : 0 < m := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2)
    (scale_ready j A).1) mb
  have fee := (under_limit q b m mp mb (amount A q i)).mp fun n => (row n).2
  refine ⟨_,(stationsFor_ok _ _ _ _ hh _).mp (row 0).1,?_⟩
  rw [amount,quote_ok _ _ hi] at fee
  exact fee

theorem cutoff_of_small (small : Small q base) {j A : ℕ}
    (hj : 100000 ≤ j) (ha : 0 < A) (n : ℕ) : cutoff j A n = true := by
  let b := base j A
  let m := b^j
  have hb : 2 ≤ b := (scale_ready j A).1
  have hbm : b ≤ m := by
    simpa only [m,pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ j)
  rw [cutoff]
  apply decide_eq_true
  intro i mem
  obtain ⟨H,L,I,test,coded,hh,hi,_⟩ := valid (by decide : 1 < q) hj ha
    (show b = q ^ start j A from rfl) (show m = b ^ j from rfl)
    (scale_ready j A).2 mem
  obtain ⟨s,hs,fee⟩ := small j hj A ha H test L I coded
  have best := station_ok hh hi hs
  refine ⟨(stationsFor_ok _ _ _ _ hh _).mpr best.1,?_⟩
  apply (under_limit q b m (by omega) hbm (amount A q i)).mpr _ n
  rw [amount,quote_ok _ _ hi]
  exact best.2.trans fee

theorem criterion : (∀ u v n, finiteAt u v n = true) ↔ Small q base :=
  ⟨below_at_every_precision,fun small u v n => cutoff_of_small small
    (by omega : 100000 ≤ 100000+u) (Nat.succ_pos v) n⟩

end ResidueGrowth.Grid
