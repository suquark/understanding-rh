module
public import Supplement.Counting.AllLengths
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K S X : Type} [Field K] [Fintype X] {V : Set (Obj K S)}
  {L : Layout S X} {u : X → K} {W : Finset (X → K)} {n m c e : ℕ}

lemma short_rat (c : ℕ) (z : ℚ) :
    ShortEntry (c:ℝ) z ↔ ∃ a : ℤ, (a:ℚ) = z ∧ |a| ≤ 2^c :=
  short_iff (RingEquiv.refl _) _ _

lemma short_finite [Finite K] (c : ℝ) (z : K) : ShortEntry c z := by
  intro E
  let _ : Finite ℚ := Finite.of_injective E E.injective
  exact (not_finite ℚ).elim

lemma amount (he : 0 < e) :
    m^e ≤ 2^n ↔ (m:ℝ) ≤ 2 ^ ((n:ℝ)/e) := by
  rw [←pow_le_pow_iff_left₀ (show (0:ℝ) ≤ m by positivity) (show (0:ℝ) ≤ 2 ^ ((n:ℝ)/e) by positivity) he.ne',
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne'),Real.rpow_natCast]
  norm_cast


end TensorBlocks
