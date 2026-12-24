import RH.Digits.Parameters.BinaryCompute
/-! Both fans use the same ranks. The selected intervals each contain
B^371 cells. Ranks zero, nx+1 and bins+1 are the two tails and the gap. -/
namespace UniformDigits.BinaryCompute
set_option exponentiation.threshold 400

def nx (B : ℕ) : ℕ := B^371
def ny (B : ℕ) : ℕ := nx B
def bins (B : ℕ) : ℕ := 2 * nx B + 1

theorem nx_le (B : ℕ) (_hB : 0 < B) : nx B ≤ bins B := by unfold bins; omega
theorem B_two (v : Params) : 2 ≤ v.B := (by decide : 2 ≤ 16).trans v.precision_min

abbrev Lhs (v : Params) := Fin (nx v.B)
abbrev Rhs (v : Params) := Fin (ny v.B)
abbrev Face (v : Params) := Fin (bins v.B + 1)
abbrev Rank (v : Params) := Fin (bins v.B + 2)

def edge (v : Params) (_b : Bool) := nx v.B
def topEdge (v : Params) (b : Bool) := edge v b + 1

def low (v : Params) (b : Bool) (i : Rank v) : Prop :=
  1 ≤ i.val ∧ i.val < edge v b + 1
def high (v : Params) (b : Bool) (i : Rank v) : Prop :=
  topEdge v b + 1 ≤ i.val ∧ i.val < bins v.B + 1

def omitted (v : Params) (i : Rank v) : Prop :=
  ¬low v false i ∧ ¬high v false i

instance (v : Params) (b : Bool) (i : Rank v) : Decidable (low v b i) := by
  unfold low; infer_instance
instance (v : Params) (b : Bool) (i : Rank v) : Decidable (high v b i) := by
  unfold high; infer_instance
instance (v : Params) : DecidablePred (omitted v) := fun i => by
  unfold omitted; infer_instance

theorem top_le (v : Params) (b : Bool) : topEdge v b + ny v.B ≤ bins v.B := by
  unfold bins topEdge edge ny
  omega

def xFace (v : Params) (_b : Bool) (k : Lhs v) : Face v :=
  ⟨k.val, by have := k.isLt; unfold bins; omega⟩
def yFace (v : Params) (b : Bool) (k : Rhs v) : Face v :=
  ⟨topEdge v b + k.val, by have := k.isLt; have := top_le v b; omega⟩

def xRank (v : Params) (b : Bool) (k : Lhs v) : Rank v := (xFace v b k).succ
def yRank (v : Params) (b : Bool) (k : Rhs v) : Rank v := (yFace v b k).succ

theorem x_low (v : Params) (b : Bool) (k : Lhs v) : low v b (xRank v b k) := by
  have := k.isLt
  simp only [low,edge,xRank,xFace,Fin.val_succ]
  omega

theorem y_high (v : Params) (b : Bool) (k : Rhs v) : high v b (yRank v b k) := by
  have := k.isLt
  have := top_le v b
  simp only [high,yRank,yFace,Fin.val_succ]
  omega

theorem high_not_low {v : Params} {b : Bool} {i : Rank v} (h : high v b i) : ¬low v b i := by
  unfold high topEdge at h
  unfold low
  omega

theorem low_of_not_high (v : Params) (b : Bool) {i : Rank v} (ho : ¬omitted v i)
    (h : ¬high v b i) : low v b i :=
  Classical.byContradiction fun no => ho ⟨no,h⟩

theorem omitted_iff (v : Params) (i : Rank v) :
    omitted v i ↔ i.val = 0 ∨ i.val = nx v.B + 1 ∨ i.val = bins v.B + 1 := by
  have h : i.val < bins v.B + 2 := i.isLt
  unfold omitted low high topEdge edge bins at *
  omega

end UniformDigits.BinaryCompute
