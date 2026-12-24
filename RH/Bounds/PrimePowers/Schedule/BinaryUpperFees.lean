-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Sensors.ProductFormula
import RH.Bounds.PrimePowers.Sensors.BinarySensorInitial
import RH.Bounds.PrimePowers.Sector.SectorLow
import Mathlib.Tactic.FieldSimp

/-! One batch installs every initial interval for every output.
The final window reuses the same upper bound with the new coefficient
of the reciprocal cutoffs. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Activation Primes Finset Disk.Binary
open Disk.Binary.Sensor
open scoped Classical

namespace BinaryUpper
variable {L ι : Type} [Fintype ι] {n : ℕ}
    (y : Fin n → L → 𝓞 ℚ) (f : ι → Tent)

def batch : Sensors (𝓞 ℚ) L where
  I := ι × Fin n
  tent j := f j.1
  z j := y j.2

variable [Fintype L] {V : View Plane L}
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
    {h : ℝ}

omit [Fintype L] in
theorem batch_sum (d : ι → ℝ) :
    (∑ j : (batch y f).I, 1 / d j.1) = n * ∑ a, 1 / d a := by
  change (∑ j : ι × Fin n, 1 / d j.1) = _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  simp

variable {J t : ℕ} {L core B : Band}

/-- One bound for the first installation and for its use in the final window. -/
theorem first_bound (init : Initial J t L core B) (hJ : 1 ≤ J) :
    (b t:ℝ) / X J t * ((m J t:ℝ)^2 * (b t:ℝ)^60 +
      1/(m J t:ℝ)^8 * (∑ a : Piece B, 1 / lo a)) ≤ 2 := by
  have hb : (1:ℝ) ≤ b t := by exact_mod_cast b_pos t
  have bm : (b t:ℝ) ≤ m J t := by exact_mod_cast Nat.le_self_pow (by omega : J ≠ 0) (b t)
  have bp := zero_lt_one.trans_le hb
  have mp := bp.trans_le bm
  have xp : (0:ℝ) < X J t := by exact_mod_cast X_pos J t
  have total : (∑ a : Piece B, 1 / lo a) ≤ (m J t:ℝ)^5 * ((m J t:ℝ) * X J t) := by
    calc
      _ ≤ ∑ _ : Piece B, (b t:ℝ) * X J t := by
        refine sum_le_sum fun a _ => ?_
        have hd := (init.range a).1
        exact (one_div_le (lt_of_lt_of_le (by positivity) hd) (by positivity)).mpr hd
      _ = (B.card:ℝ) * ((b t:ℝ) * X J t) := by simp [Piece, Band.card]
      _ ≤ _ := by gcongr; exact_mod_cast init.card
  calc
    _ ≤ (b t:ℝ) / X J t * ((m J t:ℝ)^2 * (b t:ℝ)^60 +
      1/(m J t:ℝ)^8 * ((m J t:ℝ)^5 * ((m J t:ℝ) * X J t))) := by gcongr
    _ ≤ 1/(b t:ℝ)^39 + 1/(m J t:ℝ) := by
      have eq : (X J t:ℝ) = (m J t:ℝ)^2 * (b t:ℝ)^100 := by unfold X; push_cast; rfl
      rw [eq]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right bm (pow_nonneg bp.le 39)]
    _ ≤ 2 := by
      have hm := hb.trans bm
      have h₁ := one_le_pow₀ hb (n:=39)
      exact (add_le_add (div_le_self (by norm_num) h₁) (div_le_self (by norm_num) hm)).trans
        (by norm_num)

end BinaryUpper
end
