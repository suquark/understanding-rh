import RH.Digits.Tables.BinaryComputePair
import RH.Digits.Tables.WeightTableTerms
import RH.Digits.Arithmetic.WeightBoundDefs
import RH.Digits.Rows.WeightInput
import Mathlib.Data.Fin.Tuple.Basic

/-! Entry k is the first piece of row k+1. Its range depends only on
that row, so a history is the product of the indicated finite ranges. -/
namespace UniformDigits.Weight.Table
open OneCompute
open BinaryCompute (Params Start degree)
open Budget (Picks T F T_pos F_pos)

abbrev Choice (v : Params) (k : ℕ) := Fin (2 * T v (k+1) * F v)
abbrev History (v : Params) (j : ℕ) := ∀ k : Fin j, Choice v k
abbrev State (v : Params) (j : ℕ) := Start v × History v j

variable (v : Params) (j : ℕ)

theorem range_pos : 0 < 2 * T v (j+1) * F v :=
  Nat.mul_pos (Nat.mul_pos (by decide) (T_pos v _)) (F_pos v)

def zeros : History v j := fun k => ⟨0,range_pos v k⟩

def initial (s : Start v) : Input := ⟨s.1, s.2.1, s.2.2.val, []⟩

def stageInput (i : State v j) : Input :=
  { initial v i.1 with pieces := List.ofFn fun k => (i.2 k).val }

theorem pick_eq (i : State v j) {k : ℕ} (hk : k < j) :
    (stageInput v j i).pick k = (i.2 ⟨k,hk⟩).val := by
  simp [Input.pick, stageInput, hk]

/-- The integer program fills every still unassigned entry with zero. -/
theorem stage_picks (i : State v j) : Picks v (stageInput v j i) := by
  rintro (_ | k) hk _
  · exact False.elim (Nat.lt_irrefl _ hk)
  rw [Nat.add_sub_cancel]
  by_cases h : k < j
  · rw [pick_eq v j i h]
    exact (i.2 ⟨k,h⟩).isLt
  simpa [Input.pick, stageInput, List.getElem?_ofFn, h] using range_pos v k

/-- A completed prefix is exactly a shorter prefix and its last integer. -/
def splitHistory : History v (j+1) ≃ History v j × Choice v j :=
  (Fin.snocEquiv (fun k : Fin (j+1) => Choice v k)).symm.trans (Equiv.prodComm ..)

def old (i : State v (j+1)) : State v j := (i.1, Fin.init i.2)

theorem pick_next (i : State v (j+1)) {k : ℕ} (hk : k < j) :
    (stageInput v (j+1) i).pick k = (stageInput v j (old v j i)).pick k := by
  rw [pick_eq v (j+1) i (Nat.lt_succ_of_lt hk), pick_eq _ _ _ hk]
  rfl

theorem input_next {k : ℕ} (hk : k ≤ j) (hj : j < degree v) :
    rowInput v (stageInput v (j+1)) k = rowInput v (stageInput v j) k ∘ old v j := by
  funext i
  exact Program.input_agree v rfl rfl rfl (fun _ h => pick_next v j i (h.trans_le hk))
    (hk.trans_lt hj)

end UniformDigits.Weight.Table
