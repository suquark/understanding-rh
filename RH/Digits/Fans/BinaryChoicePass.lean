import RH.Digits.Fans.BinaryChoiceGrid
import RH.Digits.Depth.BinaryConvex

/-! Each selected pair contains one ordinary cell of each interval.
The central gap has two finite endpoints but is too wide to pass.
The two tails carry no input slot. -/
namespace UniformDigits.BinaryChoice
open BinaryCompute BinarySquare
open scoped Classical
noncomputable section
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
variable (v : Params)

abbrev grid (v : Params) := BinaryConvex.grid v.B v.precision_min

theorem kept_middle {i : Rank v} (h : ¬ omitted v i) : middle v i := by
  rw [omitted_iff] at h
  have bound : i.val < bins v.B+2 := i.isLt
  unfold middle
  omega

private theorem run_bound : (v.B:ℝ)^121 + 1/(v.B:ℝ)^200 ≤ (v.B:ℝ)^130 := by
  have g : 1/(v.B:ℝ)^200 ≤ 1 := (grid v).smallg
  have one := one_le_pow₀ (n:=121) (BinaryConvex.base_one v.B v.precision_min)
  have big := BinaryProfile.slack (BinaryConvex.base_ge v.B v.precision_min) 121 130 (by decide)
  linarith only [g,one,big]

theorem valid (i : Rank v) : (grid v).valid (bin v i) ↔ ¬ omitted v i := by
  constructor
  · intro ok drop
    by_cases hm : middle v i
    · have gap : i.val = nx v.B+1 := by
        rw [omitted_iff] at drop
        unfold middle at hm
        omega
      have width := ok.2.2
      rw [bin,ite_eq_left hm] at width
      change mark v i.val - mark v (i.val-1) ≤ (grid v).w at width
      rw [gap,Nat.add_sub_cancel,
        mark_right,mark_left] at width
      change (grid v).g - -(grid v).g ≤ (grid v).w at width
      linarith only [width,(grid v).thin,(grid v).pos]
    have e := ok.2.1
    rw [bin,ite_eq_right hm] at e
    exact (lt_add_one ((v.B:ℝ)^130)).not_ge e
  · intro kept
    have hm := kept_middle v kept
    rw [omitted_iff] at kept
    rw [bin,ite_eq_left hm]
    change -(v.B:ℝ)^130 ≤ mark v (i.val-1) ∧ mark v i.val ≤ (v.B:ℝ)^130 ∧
      mark v i.val - mark v (i.val-1) ≤ 1/(v.B:ℝ)^250
    unfold middle at hm
    refine ⟨le_trans ?_ (ordered v (Nat.zero_le _)),
      (ordered v (show i.val ≤ bins v.B by omega)).trans ?_,?_⟩
    · rw [mark_start]
      linarith only [run_bound v]
    · rw [mark_end]
      exact run_bound v
    rw [← mark_step v (i.val-1) (by omega), Nat.sub_add_cancel hm.1]

theorem edge_mark (b : Bool) : mark v (edge v b) = -(grid v).g := mark_left v
theorem top_mark (b : Bool) : mark v (topEdge v b) = (grid v).g := mark_right v

theorem valid_low (b : Bool) {i : Rank v} (h : (grid v).valid (bin v i)) :
    low v b i ↔ (bin v i).hi ≤ -(grid v).g := by
  have hm := kept_middle v ((valid v i).mp h)
  rw [bin,ite_eq_left hm,←edge_mark v b]
  change low v b i ↔ mark v i.val ≤ mark v (edge v b)
  rw [mark_iff,low]
  have := hm.1
  omega

theorem valid_high (b : Bool) {i : Rank v} (h : (grid v).valid (bin v i)) :
    high v b i ↔ (grid v).g ≤ (bin v i).lo := by
  have hm := kept_middle v ((valid v i).mp h)
  rw [bin,ite_eq_left hm,←top_mark v b]
  change high v b i ↔ mark v (topEdge v b) ≤ mark v (i.val-1)
  rw [mark_iff,high]
  unfold middle at hm
  omega

theorem pass_groups (b : Bool) {i j : Rank v} (h : (grid v).pass b (bin v i) (bin v j)) :
    low v b i ∧ high v b j :=
  ⟨(valid_low v b h.1).mpr h.2.2.1,(valid_high v b h.2.1).mpr h.2.2.2⟩

theorem pass (b : Bool) (i j : Rank v) :
    (grid v).pass b (bin v i) (bin v j) ↔
    ∃ x : Lhs v, ∃ y : Rhs v, i = xRank v b x ∧ j = yRank v b y := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := pass_groups v b h
    unfold low edge at l
    unfold high topEdge edge bins at r
    refine ⟨⟨i.val-1,by omega⟩,⟨j.val-1-topEdge v b,?_⟩,?_,?_⟩
    · unfold topEdge edge ny
      omega
    · apply Fin.ext
      simp only [xRank,xFace,Fin.val_succ]
      omega
    · apply Fin.ext
      simp only [yRank,yFace,topEdge,edge,Fin.val_succ]
      omega
  · rintro ⟨x,y,rfl,rfl⟩
    have hx := x_low v b x
    have hy := y_high v b y
    have left := (valid v (xRank v b x)).mpr (fun bad => bad.1 hx)
    have right := (valid v (yRank v b y)).mpr (fun bad => bad.2 hy)
    exact ⟨left,right,(valid_low v b left).mp hx,(valid_high v b right).mp hy⟩

variable (b : Bool) (x : Lhs v) (y : Rhs v)

theorem selected : (grid v).pass b (bin v (xRank v b x)) (bin v (yRank v b y)) :=
  (pass v b _ _).mpr ⟨x,y,rfl,rfl⟩

/-- Use exactly the intervals tested by the square in the multiplicity proof. -/
def fan : (layout v).layout.Fan where
  a₀ := (bin v (xRank v b x)).lo
  a := (bin v (xRank v b x)).hi
  b := (bin v (yRank v b y)).lo
  b₁ := (bin v (yRank v b y)).hi
  left := abs_le.mpr ⟨((selected v b x y).1.1.trans (bin v _).sorted), (selected v b x y).1.2.1⟩
  right := abs_le.mpr ⟨(selected v b x y).2.1.1,
    (bin v _).sorted.trans (selected v b x y).2.1.2.1⟩
  gap := by
    change 2/(v.B:ℝ)^200 ≤ _
    rw [div_eq_mul_one_div]
    change 2*(grid v).g ≤ _
    linarith only [(selected v b x y).2.2.1,(selected v b x y).2.2.2]
  lx := (selected v b x y).1.2.2
  ly := (selected v b x y).2.1.2.2

def chosen (i : Lhs v) (j : Rhs v) :=
  geometry v (fan v b i j) (bin v _).sorted (bin v _).sorted

end
end UniformDigits.BinaryChoice
