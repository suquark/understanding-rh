import RH.Digits.Holdings.BinaryChoiceView
import RH.Digits.Parameters.BinaryBoundParams

/-! The common input fan fixes the input and row lengths.
The weighted table supplies its two output lengths in Table.geo. -/

namespace UniformDigits.BinaryChoice
open OneCompute BinaryCompute
open OneLine (Scale)
open scoped Classical
noncomputable section

variable {I J : Type}

variable (v : Params)

def rowLength : ℕ := v.Qrow ^ 14

theorem row_length : rowLength v ^ 2 = v.Qrow ^ 28 := by
  rw [rowLength, ← pow_mul]

abbrev layout (v : Params) := (Scale.ofInput v).D

theorem strength_cast : (strength v : ℝ) = (layout v).layout.Z := by
  rw [strength, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  rfl

theorem strength_le_scale : strength v ≤ v.Qrow := by
  calc
    _ ≤ (v.m * (v.m^100)^210)^60 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v.precision_upper _)) _
    _ = v.m^((100*210+1)*60) := by rw [pow_mul v.m (100*210+1) 60,pow_succ' v.m (100*210),pow_mul v.m 100 210]
    _ ≤ _ := v.pow_row (by decide : (100*210+1)*60 ≤ 2000000)

theorem row_ge : (layout v).layout.Z ≤ (rowLength v : ℝ) := by
  rw [← strength_cast]
  exact Nat.cast_le.mpr ((strength_le_scale v).trans
    (le_self_pow₀ ((strength_pos v).trans_le (strength_le_scale v)) (by decide)))

/-- The two order relations allow a degenerate interval. The
construction has positive widths for all selected bins. -/
def geometry (f : (layout v).layout.Fan)
    (hx : f.a₀ ≤ f.a) (hy : f.b ≤ f.b₁) : Geometry (layout v) where
  fan := f
  left := hx
  right := hy
  input := rowLength v
  row _ := rowLength v
  out := OneFan.strength (layout v)
  input_ge := row_ge v
  row_ge _ _ _ := row_ge v
  out_ge _ _ := le_rfl

end
end UniformDigits.BinaryChoice
