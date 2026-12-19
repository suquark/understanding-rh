module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.GCD.Basic

/-! The smallest common mesh divisible by all denominators up to d+1. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Named.Joint

def denominator (d : ℕ) := (Finset.range (d+1)).lcm (fun i => i+1)
def period (d : ℕ) := denominator d - 1

theorem denominator_pos (d : ℕ) : 0 < denominator d :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _)

theorem period_succ (d : ℕ) : period d + 1 = denominator d :=
  Nat.sub_add_cancel (denominator_pos d)

theorem fixed {m d : ℕ} (h : m ≤ d) : m+1 ∣ period d + 1 := by
  rw [period_succ]
  exact Finset.dvd_lcm (f:=fun i : ℕ => i+1) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem absorbs {m d : ℕ} (pos : 0 < m) (h : m ≤ d+1) : m ∣ period d + 1 := by
  cases m with
  | zero => cases pos
  | succ i => exact fixed (Nat.le_of_succ_le_succ h)

theorem period_ge (d : ℕ) : d ≤ period d :=
  Nat.le_of_succ_le_succ (Nat.le_of_dvd (Nat.succ_pos _) (fixed le_rfl))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Named.Joint
end
