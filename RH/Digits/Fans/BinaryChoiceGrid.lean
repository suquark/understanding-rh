import RH.Digits.Splitting.GroupPath
import RH.Digits.Parameters.BinaryChoiceScale
import RH.Digits.Fans.BinaryComputeBins
import RH.Digits.Depth.BinarySquare

/-!
Ranks zero and n+1 are the lower and upper tails. Each middle rank
k+1 is bounded by cut k and cut k+1. The wide middle sector is the gap and supplies neither input.
-/

namespace UniformDigits.BinaryChoice
open BinaryCompute BinarySquare
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell axis axis_inner)
open scoped RealInnerProductSpace Classical
noncomputable section

set_option maxRecDepth 4000
set_option exponentiation.threshold 400
variable (v : Params)

/-- The one exceptional step is the gap from -g to g. Both signs
use these same rays. Only the two regular runs supply input slots. -/
def mark (j : ℕ) : ℝ :=
  if j ≤ nx v.B then
    (j - (nx v.B:ℝ))/(v.B:ℝ)^250 - 1/(v.B:ℝ)^200
  else
    (j - (nx v.B:ℝ) - 1)/(v.B:ℝ)^250 + 1/(v.B:ℝ)^200

theorem mark_left : mark v (nx v.B) = -(1/(v.B:ℝ)^200) := by
  rw [mark,ite_eq_left le_rfl,sub_self,zero_div,zero_sub]

theorem mark_right : mark v (nx v.B + 1) = 1/(v.B:ℝ)^200 := by
  rw [mark,ite_eq_right (Nat.not_succ_le_self _),Nat.cast_add,Nat.cast_one,
    add_sub_cancel_left,sub_self,zero_div,zero_add]

theorem mark_step (i : ℕ) (h : i ≠ nx v.B) :
    mark v (i+1) - mark v i = 1 / (v.B:ℝ)^250 := by
  by_cases le : i ≤ nx v.B
  · rw [mark,mark,ite_eq_left (by omega : i+1 ≤ nx v.B),ite_eq_left le,Nat.cast_add,Nat.cast_one]
    ring
  rw [mark,mark,ite_eq_right (by omega : ¬i+1 ≤ nx v.B),ite_eq_right le,Nat.cast_add,Nat.cast_one]
  ring

theorem marks_strict : StrictMono (mark v) := by
  have hb : 0 < (v.B:ℝ) := Nat.cast_pos.mpr (B_pos v)
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i = nx v.B
  · rw [h,mark_left,mark_right]
    have hg : 0 < 1/(v.B:ℝ)^200 := one_div_pos.mpr (pow_pos hb _)
    exact (neg_lt_zero.mpr hg).trans hg
  apply sub_pos.mp
  rw [mark_step v i h]
  exact one_div_pos.mpr (pow_pos hb _)

theorem ordered {i j : ℕ} (h : i ≤ j) : mark v i ≤ mark v j :=
  (marks_strict v).monotone h

theorem mark_iff {i j : ℕ} : mark v i ≤ mark v j ↔ i ≤ j := (marks_strict v).le_iff_le

theorem run_width : (nx v.B:ℝ)/(v.B:ℝ)^250 = (v.B:ℝ)^121 := by
  have h : (0:ℝ) < v.B := Nat.cast_pos.mpr (B_pos v)
  rw [nx,Nat.cast_pow,show (371:ℕ) = 121 + 250 by decide,pow_add,
    mul_div_cancel_right₀ _ (pow_pos h _).ne']

theorem mark_start : mark v 0 = -(v.B:ℝ)^121 - 1/(v.B:ℝ)^200 := by
  rw [mark,ite_eq_left (Nat.zero_le _),Nat.cast_zero,zero_sub,neg_div,run_width]

theorem mark_end : mark v (bins v.B) = (v.B:ℝ)^121 + 1/(v.B:ℝ)^200 := by
  have h : ¬bins v.B ≤ nx v.B := by unfold bins; omega
  rw [mark,ite_eq_right h]
  have e : (bins v.B:ℝ)-(nx v.B:ℝ)-1 = (nx v.B:ℝ) := by
    rw [bins,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [e,run_width]

def middle (i : Rank v) := 1 ≤ i.val ∧ i.val < bins v.B+1

def bin (i : Rank v) : Bin :=
  if middle v i then
    ⟨mark v (i.val-1), mark v i.val, ordered v (Nat.sub_le _ _)⟩
  else ⟨(v.B:ℝ)^130 + 1, (v.B:ℝ)^130 + 1, le_rfl⟩

def direction (j : ℕ) : Plane := normal (mark v j)
theorem direction_ne (j : ℕ) : direction v j ≠ 0 := normal_ne _

def stop (j : ℕ) := tips (rowLength v) (layout v).layout.Z (-direction v j)
def carry (j : ℕ) := tips (rowLength v) (layout v).layout.Z (direction v j)

def points (S : Finset Plane) : Rank v → Finset Plane :=
  BinaryInitial.path (stop v) (carry v) S (bins v.B + 1)

theorem carried (S : Finset Plane) (i : Rank v) (j : ℕ) (hj : j < i.val) :
    carry v j ⊆ points v S i := fun _ hp =>
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,hp⟩))

theorem stopped (S : Finset Plane) (i : Rank v) (h : i.val < bins v.B + 1) :
    stop v i.val ⊆ points v S i := by
  simp only [points,BinaryInitial.path,ite_eq_left h]
  exact Finset.subset_union_right

theorem input_subset (S : Finset Plane) (i : Rank v) (hi : middle v i) :
    corners (rowLength v) (layout v).layout.Z (bin v i).lo (bin v i).hi ⊆ points v S i := by
  simp only [bin,ite_eq_left hi,corners]
  unfold middle at hi
  exact Finset.union_subset (carried v S i (i.val-1) (by omega)) (stopped v S i hi.2)

def cell (S : Finset Plane) (i : Rank v) := Cell.hull (points v S i)

/-- A weak packet must pass every earlier test strictly and stop at its
own test. The last packet has no further test. -/
def region (i : Rank v) (p : Point) :=
  (∀ j < i.val, mark v j * p.1 < p.2) ∧
  (i.val < bins v.B + 1 → p.2 < mark v i.val * p.1)

theorem x_mid (b : Bool) (i : Lhs v) : middle v (xRank v b i) := by
  have h := x_low v b i
  have t := top_le v b
  unfold topEdge at t
  exact ⟨h.1,lt_of_lt_of_le h.2 (by omega)⟩

theorem y_mid (b : Bool) (j : Rhs v) : middle v (yRank v b j) := by
  have h := y_high v b j
  exact ⟨(Nat.le_add_left 1 (topEdge v b)).trans h.1,h.2⟩

theorem x_injective (b : Bool) : Function.Injective (xRank v b) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [xRank, xFace, Fin.val_succ] at e
  exact Fin.ext (by omega)

theorem y_injective (b : Bool) : Function.Injective (yRank v b) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [yRank, yFace, Fin.val_succ] at e
  exact Fin.ext (by omega)

theorem old_sites (S : Finset Plane) (i : Rank v) : S ⊆ points v S i := by
  exact Finset.subset_union_left.trans Finset.subset_union_left

/-- Failure of any inherited strict inequality uses its own two
tips, so no assignment of a boundary point to a sector is required. -/
theorem external (S : Finset Plane) (i : Rank v) (p : Point) (hp : ¬ region v i p) :
    (layout v).layout.Z * ‖vec p‖ ≤ (cell v S i).support (vec p) := by
  have hit (z : Plane) (hz : z ≠ 0)
      (sub : tips (rowLength v) (layout v).layout.Z z ⊆ points v S i)
      (h : ⟪z,vec p⟫ ≤ 0) : (layout v).layout.Z * ‖vec p‖ ≤ (cell v S i).support (vec p) :=
    tips_bound (layout v).layout.Z_pos.le (row_ge v) hz
      (fun _ hs => Cell.mem_hull (sub hs)) _ h
  by_contra! h
  apply hp
  constructor
  · intro j hj
    by_contra! e
    exact h.not_ge (hit _ (direction_ne v j) (carried v S i j hj) (by
      norm_num [direction,normal,OAI.NumberTheory.ExtendedRiemannHypothesis.plane_inner,vec]
      linarith only [e]))
  · intro hi
    by_contra! e
    exact h.not_ge (hit _ (neg_ne_zero.mpr (direction_ne v i.val)) (stopped v S i hi) (by
      norm_num [direction,normal,OAI.NumberTheory.ExtendedRiemannHypothesis.plane_inner,vec]
      linarith only [e]))

variable {v} {i j : Rank v} {p : Point}

theorem side {k : ℕ} (hk : k ≤ bins v.B) (h : region v i p) (hp : 0 < p.1) :
    (i.val < k+1 → p.2 < mark v k * p.1) ∧
    (k+1 ≤ i.val → mark v k * p.1 < p.2) :=
  ⟨fun small => (h.2 (by omega)).trans_le
    (mul_le_mul_of_nonneg_right (ordered v (by omega)) hp.le), h.1 k⟩

private theorem before (hij : i < j) (hi : region v i p) (hj : region v j p) : False :=
  (hi.2 (show i.val < bins v.B+1 from lt_of_lt_of_le (show i.val < j.val from hij)
    (Nat.le_of_lt_succ j.isLt))).not_ge (hj.1 i.val hij).le

theorem exclusive (hi : region v i p) (hj : region v j p) : i = j :=
  le_antisymm (le_of_not_gt (fun h => before h hj hi)) (le_of_not_gt (fun h => before h hi hj))

end
end UniformDigits.BinaryChoice
