import Supplement.Counting.SquareCounts

/-! The signed obstruction used in the RH proof and its multiset form
have the same constants at every length. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Diagonal Crossing
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Repeat
open Finset
open scoped Classical
variable {D R k L m : ℕ}

local notation "d₀" => (4*baseD)
local notation "r₀" => (TensorBlocks.Side.rate baseD baseR)

theorem all_lengths (L : ℕ) (hl : 0 < L) :
    Collision d₀ (r₀+r₀+8) L :=
  no_length_iff_collision.mp (inputNoLength L hl)

private theorem package {d r : ℕ} (hd : 0<d)
    (h : ∀ L > 0, Collision d (r+r+8) L) :
    ∃ d b : ℕ, 0 < d ∧ 0 < b ∧ ∀ L > 0, Collision d b L :=
  ⟨d,r+r+8,hd,Nat.succ_pos _,h⟩

theorem obstruction : ∃ d b : ℕ, 0 < d ∧ 0 < b ∧ ∀ L > 0, Collision d b L :=
  package (d:=d₀) (r:=r₀) inputD_pos all_lengths

/-- The same obstruction stated with the integer form used in the price test. -/
theorem all_lengths_signed (L : ℕ) (hl : 0 < L)
    (t : Fin m → Term L) (card : m^d₀ ≤ 2^L)
    (bits : ∀ i, Patch.EntryBits (t i) 0) :
    ∃ f : I L → ℤ, (∀ x, |f x| ≤ 2^((r₀+r₀+8)*L)) ∧
      (∀ i, f ⬝ᵥ row (t i) = 0) ∧ f ⬝ᵥ Y ≠ 0 := by
  have h : ¬ determines (2^((r₀+r₀+8)*L)) t := by
    obtain ⟨H,H',b,b',same,diff⟩ := all_lengths L hl m t card bits
    exact fun pass => diff (pass H H' b b' same)
  rw [determines_iff] at h
  push Not at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem no_pass_of_collision (h : Collision D (R+R+8) L) :
    passes D R L = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,passes_iff_counts]
  rintro ⟨m,t,card,bits,ok⟩
  have bound : m^D ≤ 2^L := by
    refine (Nat.pow_le_pow_left card _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  obtain ⟨H,H',b,b',same,diff⟩ := h m t bound bits
  exact diff (ok H H' b b' same)

theorem never_passes (L : ℕ) (hl : 0 < L) :
    passes d₀ r₀ L = false :=
  no_pass_of_collision (D:=d₀) (R:=r₀) (all_lengths L hl)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Repeat
end
