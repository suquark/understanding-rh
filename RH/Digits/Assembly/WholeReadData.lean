import RH.Digits.Correction.WholeReadRaw
import RH.Digits.Assembly.WholeTable
import RH.Digits.Assembly.WholeTotals
import RH.Digits.Carries.WholeModulo
import Mathlib.Algebra.BigOperators.ModEq

/-! At the midpoint, E and the two opposite rays supply the low
part of the right share. Summing the free corrections gives C_Σ. -/
namespace UniformDigits.Whole
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open BinaryCompute BinaryRead Filter
open scoped Classical
noncomputable section

variable {Ω : Type*} {μ : Filter Ω} (v : Params) (n : ℕ)

theorem err_eq (i : Index v) (l : Fin n) (b : Block v n i) :
    err v n i l b.1 = z v n i l b.1 - 2^i.val * o v n i l b.1 :=
  (Weight.Table.rawTerms (atPosition v i) n).E_eq l b.1

theorem parts_low (i : Index v) (l : Fin n) (b : Block v n i) :
    (uMinus v n i l b + uPlus v n i l b) % 2^i.val = err v n i l b.1 % 2^i.val := by
  have h := Int.ModEq.of_dvd
    (pow_dvd_pow (2:ℤ) (Finset.mem_Ico.mp i.property).2.le) (parts_eq v n i l b)
  rw [err_eq]
  exact h.trans (Int.modEq_iff_dvd.mpr (by
    rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)))

variable (J : Ice μ (ZMod 2))

theorem stage_E (i : Index v) (l : Fin n) :
    Available J (stage v n) (Cell.seg axis) (fun e => err v n i l (e i).1) :=
  (read_raw (atPosition v i) n J l).pull (proj v n i)
    ((stage_more v n i).trans (stage v n).le_center)

theorem stage_right (i : Index v) (l : Fin n) :
    Available J (stage v n) (Cell.seg axis) (fun e => uPlus v n i l (e i) % 2^i.val) :=
  low (m := i.val) (N := splitHeight v) (stage_minus v n i l) (stage_plus v n i l)
    (stage_E v n J i l) (fun e => parts_low v n i l (e i))

def correctionAt (i : Index v) (l : Fin n) (b : Block v n i) : ℤ :=
  err v n i l b.1 - uPlus v n i l b % 2^i.val

def adjustment (e : Assign v n) (l : Fin n) : ℤ :=
  ∑ i, correctionAt v n i l (e i)

theorem adjustment_free :
    Available J (stage v n) (Cell.seg axis) (adjustment v n) := by
  apply Available.tuple (z := fun l e => adjustment v n e l)
  intro l
  let d := fun (i : Index v) (e : Assign v n) => correctionAt v n i l (e i)
  have h (i : Index v) : Available J (stage v n) (Cell.seg axis) (d i) :=
    (stage_E v n J i l).compute (stage_right v n J i l) (· - ·)
  exact (Available.tuple (z := d) h).map (fun w => ∑ i, w i)

end
end UniformDigits.Whole
