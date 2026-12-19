module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Order.Fin.Basic

/-!
A logarithmic mesh and its translates. Dispersion bounds the loss at
left endpoints when we trim each cell. The rational cuts are constructed
independently of the sample.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset

noncomputable section

@[expose] public section

/-- A near-uniform mesh on `[0, B]`. -/
structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))

namespace Mesh

variable {B : ℝ} {N : ℕ} (g : Mesh B N)

def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B

def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B

theorem bounds (i : Fin N) (k : ℤ) :
    k * B ≤ g.left i k ∧ g.right i k ≤ k * B + B := by
  constructor
  · have : 0 ≤ g.cut i := g.zero ▸ g.mono (Nat.zero_le _)
    exact le_add_of_nonneg_left this
  · unfold right
    rw [add_comm _ B]
    exact add_le_add_left ((g.mono i.isLt).trans_eq g.last) _

theorem length (i : Fin N) (k : ℤ) :
    g.right i k - g.left i k ∈ Set.Icc (B / N / 2) (2 * (B / N)) := by
  simpa [left, right] using g.width i

private theorem ordered {k l : ℤ} (i j : Fin N) (h : k < l) :
    g.right i k ≤ g.left j l := by
  have : k * B + B ≤ l * B := by
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ g.period_pos.le
    exact_mod_cast Int.add_one_le_iff.mpr h
  exact ((g.bounds i k).2.trans this).trans (g.bounds j l).1

theorem separated {i j : Fin N} (hne : i ≠ j) (k l : ℤ) :
    g.right i k ≤ g.left j l ∨ g.right j l ≤ g.left i k := by
  rcases lt_trichotomy k l with h | rfl | h
  · left; exact g.ordered _ _ h
  · rcases lt_or_gt_of_ne hne with h | h
    · left; exact add_le_add_left (g.mono h) _
    · right; exact add_le_add_left (g.mono h) _
  · right; exact g.ordered _ _ h

theorem right_eq_left (i : Fin N) (k : ℤ) :
    ∃ j l, (l = k ∨ l = k + 1) ∧ g.right i k = g.left j l := by
  rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
  · exact ⟨⟨_, h⟩, k, Or.inl rfl, rfl⟩
  · refine ⟨⟨0, g.size_pos⟩, k + 1, Or.inr rfl, ?_⟩
    simp [left, right, h, g.last, g.zero]
    ring

/-- Every real number lies in some lifted cell. -/
theorem cover (x : ℝ) : ∃ i k, g.left i k ≤ x ∧ x ≤ g.right i k := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico g.period_pos x 0
  rw [zero_add, zsmul_eq_mul] at hk
  -- Find first right endpoint after x.
  have H : ∃ n, x - k * B < g.cut n := ⟨N, by rw [g.last]; exact hk.2⟩
  have hright := Nat.find_spec H
  have hle : Nat.find H ≤ N := Nat.find_min' H (show x - k * B < g.cut N by
    rw [g.last]; exact hk.2)
  rcases Nat.eq_zero_or_pos (Nat.find H) with h | h
  · rw [h, g.zero] at hright
    exact False.elim (not_lt_of_ge hk.1 hright)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hleft := Nat.find_min H (m := i) (by omega)
    rw [hi] at hright hle
    exact ⟨⟨i, hle⟩, k, le_sub_iff_add_le.mp (not_lt.mp hleft),
      sub_le_iff_le_add.mp hright.le⟩

end Mesh

end

variable {B : ℝ} {N : ℕ}

/-- Every translate has at most one sample within `3 * δ` of a left endpoint in a
fixed period. -/
@[expose] public def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
