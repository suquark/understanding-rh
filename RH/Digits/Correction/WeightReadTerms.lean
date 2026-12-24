import RH.Digits.Correction.WeightReadMod
import RH.Digits.Correction.WeightTransportDefs
import Mathlib.Algebra.BigOperators.ModEq

/-! Each summand on the N side depends on A and earlier first pieces.
On the R side a previous second piece is used only through its residue. -/
namespace UniformDigits.Weight.Read
open Finset OnePolynomial
open PositiveRead (Rules)
variable {K I : Type*} {q : ℤ} {H : Rules K I q} {U : K}
variable {v : Program.Params} {w : I → OneCompute.Input}

/-- Ordinary rows use the strict prefix of the binomial sum. At the end,
k ≥ h > 0 makes even the full mix at j-k depend only on earlier rows. -/
theorem contribution {n : ℕ} (pad : H.read U (fun i => ((w i).A : ℤ)))
    (known : ∀ k < n, H.read U (fun i => Program.S v (w i) k)) :
    H.read U (fun i => Program.Y v (w i) n) := by
  have rows (j b : ℕ) (hb : b ≤ n) : H.read U (fun i =>
      ∑ k ∈ range b, (j.choose k : ℤ) * (-(w i).A : ℤ)^(j-k) * Program.S v (w i) k) := by
    refine H.sum _ _ fun k hk => ?_
    exact H.localOp pad (known k ((mem_range.mp hk).trans_le hb))
      (fun a z => (j.choose k : ℤ) * (-a)^(j-k) * z)
  by_cases final : n = r v.m v.h
  · simp only [Program.Y, ite_eq_left final, finalDelta]
    refine H.sum _ _ fun j hj => H.apply ?_ (fun z => b v.m v.h j * Program.gamma v^(r v.m v.h-j)*z)
    unfold delta
    refine H.apply ?_ Neg.neg
    refine H.sum _ _ fun k hk => ?_
    have below := (mem_Ico.mp hj).2
    have ⟨hk, bound⟩ := mem_Ico.mp hk
    have pos := v.h_pos
    exact H.localOp pad (rows (j-k) (j-k+1) (by omega))
      (fun a z => (j.choose k : ℤ) * a^k * z)
  simp only [Program.Y, ite_eq_right final]
  exact H.apply (rows n n le_rfl) (Program.rowScale v n * ·)

/-- Read only residues with a nonzero coefficient.  In the full-depth
case the final row requests none. -/
theorem preceding {M : ℤ} {n : ℕ} (hx : H.read U (fun i => (w i).x))
    (known : ∀ k ∈ Ico 1 n, Program.coefficient v n k ≠ 0 →
      H.read U (fun i => Program.q v (w i) k % M)) :
    H.read U (fun i => Program.B v (w i) n % M) := by
  let rep := fun k i => Program.coefficient v n k * (Program.q v (w i) k % M)
  have read := H.sum (Ico 1 n) rep fun k hk => by
    by_cases zero : Program.coefficient v n k = 0
    · simpa only [rep,zero,zero_mul] using H.const U 0
    exact H.apply (known k hk zero) (Program.coefficient v n k * ·)
  have eq (i : I) : ((w i).x * ∑ k ∈ Ico 1 n, rep k i) % M =
      Program.B v (w i) n % M := by
    unfold Program.B
    exact Int.ModEq.mul_left _ (Int.ModEq.sum fun k _ => Int.ModEq.mul_left _ (Int.mod_modEq _ _))
  simpa only [eq] using H.localOp hx read (fun x c => (x*c)%M)

end UniformDigits.Weight.Read
