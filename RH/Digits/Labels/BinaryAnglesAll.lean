import RH.Digits.Labels.BinaryAngles
import RH.Digits.Tables.BinaryComputeTable
import Mathlib.Algebra.BigOperators.Fin

/-!
Count the auxiliary sum once per position and lane. Each bit
in a chosen sector is paired with every bit in the other interval.
-/
noncomputable section
namespace UniformDigits.BinaryAngles
open BinaryCompute

abbrev Idx (v : Params) (n : ℕ) := Index v × Fin n

variable (v : Params) (n : ℕ)

def count (i : Idx v n) : ℕ := (atPosition v i.1).e

theorem position_count : Fintype.card (Index v) ≤ v.m * v.b^2 := by
  change Fintype.card ↥(Finset.Ico v.m v.N) ≤ _
  rw [Fintype.card_coe, Nat.card_Ico]
  exact Nat.sub_le v.N v.m

theorem signal_count : Fintype.card (Idx v n) ≤ v.m * v.b^2 * n := by
  rw [show Fintype.card (Idx v n) = Fintype.card (Index v) * n by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]]
  exact Nat.mul_le_mul_right _ (position_count v)

end UniformDigits.BinaryAngles
end
