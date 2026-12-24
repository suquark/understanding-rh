-- Modified for the v2 source cleanup. See NOTICE.
import RH.Analysis.PrimeCounts.PrimeBound
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Arithmetic, mixing and translated prime sums for the binary partition. -/
noncomputable section
open Filter Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary

def b (t : ℕ) : ℕ := 2 ^ t
def m (J t : ℕ) : ℕ := b t ^ J
def X (J t : ℕ) : ℕ := (m J t)^2 * (b t)^100
def C (J t : ℕ) : ℕ := X J t * (b t)^4
def U (J t : ℕ) : ℕ := X J t * (b t)^2
def T (J t : ℕ) : ℝ := log (Xval (b t) (m J t))
def z (J t i : ℕ) : ℝ := 1+(i:ℝ)/C J t
def primes (J t : ℕ) : Finset Nat.Primes := (Finset.range (U J t + 1)).subtype Nat.Prime
/-- 2^138 middle bits cover the signed carry of length 2^128. -/
def extra : ℕ := 1024 * 2^128
/-- A full exceptional window must supply enough length after trimming. -/
def C₀ : ℕ := 16384 * extra
def cap : ℝ := C₀ * log 2

theorem b_pos (t : ℕ) : 0 < b t := pow_pos (by decide) _
theorem m_pos (J t : ℕ) : 0 < m J t := pow_pos (b_pos _) _
theorem X_pos (J t : ℕ) : 0 < X J t := Nat.mul_pos (pow_pos (m_pos ..) _) (pow_pos (b_pos _) _)
theorem C_pos (J t : ℕ) : 0 < C J t := Nat.mul_pos (X_pos ..) (pow_pos (b_pos _) _)
theorem U_pos (J t : ℕ) : 0 < U J t := Nat.mul_pos (X_pos ..) (pow_pos (b_pos _) _)
theorem z_pos (J t i : ℕ) : 0 < z J t i := by unfold z; positivity
theorem X_cast (J t : ℕ) : (X J t : ℝ) = Xval (b t) (m J t) := by simp [X,Xval]
theorem cap_pos : 0 < cap := by
  have h : 0 < C₀ := by decide
  exact mul_pos (by exact_mod_cast h) (log_pos (by norm_num))

theorem b_tendsto : Tendsto b atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
theorem T_tendsto (J : ℕ) : Tendsto (T J) atTop atTop :=
  (primeLog_tendsto J).comp b_tendsto

/-- The period D_P and the product over the multiples with valuation one. -/
def period (P : Finset Nat.Primes) : ℕ := ∏ p ∈ P, p.val^2
def growth (P : Finset Nat.Primes) : ℕ :=
  ∏ p ∈ P, p.val ^ (period P / p.val - period P / p.val^2)
def Pass (m : ℕ) (P : Finset Nat.Primes) : Prop :=
  growth P ^ m ≤ (2^m * m^32) ^ period P

open scoped Classical in
def selected (J t : ℕ) (e : Fin (C J t) → ℤ) (s : ℝ) : Finset Nat.Primes :=
  (primes J t).filter (fun p => ∃ i, (2:ℝ)^(e i)*z J t i.val < s*p.val/X J t ∧
    s*p.val/X J t ≤ (2:ℝ)^(e i)*z J t (i.val+1))

def bad (J t : ℕ) (e : Fin (C J t) → ℤ) : Set ℝ :=
  {u : ℝ | u ∈ Set.Icc (-log (b t)) (log (b t)) ∧ ¬ Pass (m J t) (selected J t e (exp u))}

def cell (J t : ℕ) (i : Fin (C J t)) (j : ℤ) (u : ℝ) : ℝ :=
  ∑ p ∈ primes J t, if log (z J t i.val)+j*log 2 < log p.val-T J t+u ∧
    log p.val-T J t+u ≤ log (z J t (i.val+1))+j*log 2 then dLog p else 0

end Disk.Binary
