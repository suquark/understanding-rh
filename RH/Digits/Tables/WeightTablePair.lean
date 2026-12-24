import RH.Digits.Tables.WeightTableRows
import RH.Digits.Tables.WeightTripleChoice

/-! The last row of a completed history supplies u. The last three choices
are two independent labels for xy and one for the lower cut of the final input. -/
namespace UniformDigits.Weight.Table.Pair
open OneCompute
open BinaryCompute (Params Start degree)
variable (v : Params)

abbrev original := stageInput v (degree v)
def X (a : ℕ) := coefficient v (original v) a
abbrev T (a : ℕ) := Budget.Tfinal v a
abbrev L (a : ℕ) := Budget.N v a

abbrev Finals := Triple.Choice (T v 0) (L v 0) × Fin (2*T v 1*L v 1)

def emptyFinals : Finals v :=
  (Triple.empty (T v 0) (L v 0) (Budget.Tfinal_pos v 0) (Budget.N_pos v 0),
   ⟨0, Nat.mul_pos (Nat.mul_pos (by decide) (Budget.Tfinal_pos v 1)) (Budget.N_pos v 1)⟩)

abbrev D := History v (degree v) × Finals v
def zero : D v := (zeros v (degree v), emptyFinals v)
abbrev All := Start v × D v

def prev (i : All v) : State v (degree v) := (i.1,i.2.1)

def input (i : All v) := original v (prev v i)

def fan (i : All v) : Fan :=
  [Triple.value (T v 0) (L v 0) i.2.2.1, ⟨0,i.2.2.2⟩]

private theorem diff {x y m : ℕ} (hx : x < m) (hy : y < m) :
    ((x : ℤ) - y).natAbs < m := by omega

theorem ranges (i : All v) : Budget.LeftRanges v (input v i) (fan v i) := by
  refine ⟨diff i.2.2.1.2.isLt i.2.2.1.1.isLt, ?_⟩
  have hp := stage_picks v (degree v) (prev v i)
  have h : 0 < degree v := v.m_pos.trans_le v.row_bounds.1
  exact diff (hp (degree v) h le_rfl) i.2.2.2.isLt

end UniformDigits.Weight.Table.Pair
