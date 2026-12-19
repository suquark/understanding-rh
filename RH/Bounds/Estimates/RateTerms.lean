module
public import RH.Bounds.Estimates.RatePlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two slopes are read as rationals. The first head gives the
same result as any other enumeration of this singleton. -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
open ExactPrice.Offset
namespace ExactPrice.Temperatures

variable {s : Tent} (a : Slopes s) (o : BranchOrder s)

def rise := (o.heads.all.map a.head).headD 0

def terms (extra : Bool) := plan (rise a o - a.row) (rise a o - 1/100) extra

variable (h : Straight s)
include h

theorem rise_eq (i : s.I) : (rise a o : ℝ) = (s.head i).a := by
  let := h.single
  have hx := o.heads.cover i
  unfold rise
  cases e : o.heads.all with
  | nil => simp [e] at hx
  | cons j _ => simpa [Subsingleton.elim j i] using a.head_eq i

theorem values (i : s.I) (x : ℝ) :
    s.f x = (s.head i).a*x - s.row.b ∧ s.g x = s.row x := by
  let := h.single
  constructor
  · have e : s.f x = s.head i x :=
      le_antisymm (s.f_le.mpr fun j => (congrArg (fun k => s.head k x)
        (Subsingleton.elim j i)).le) (s.head_le x i)
    rw [e,Line.eval,h.neg i,sub_eq_add_neg]
  · exact le_antisymm (s.g_le.mpr ⟨le_rfl,fun j => h.side.false j |>.elim⟩) (s.row_le x)

theorem pieces_match (i : s.I) (extra : Bool) (P : Plane) :
    let p := (s.head i).a - s.row.a
    let d := (s.head i).a - 1/100
    let start := max (p*P 0-2*s.row.b) 0
    hinges ((terms a o extra).map (pair s.row.b)) P =
      if extra then max start (d*P 0-s.row.b) else start := by
  intro p d start
  have hp : 0 < p := sub_pos.mpr (s.row_neg.trans (s.head_pos i))
  have hd : d < p := sub_lt_sub_left (s.row_neg.trans (by norm_num : (0:ℝ)<1/100)) _
  have ep : ((rise a o - a.row:ℚ):ℝ) = p := by rw [Rat.cast_sub,rise_eq a o h i,a.row_eq]
  have ed : ((rise a o - 1/100:ℚ):ℝ) = d := by
    rw [Rat.cast_sub,rise_eq a o h i]; push_cast; rfl
  have z : hinges ([] : List Pair) P = 0 := by simp
  cases extra with
  | false =>
    change hinges (([(rise a o - a.row,2)] : List Term).map _) P = start
    rw [singleton,ep,List.map_nil,z,add_zero,Rat.cast_ofNat]
  | true =>
    unfold terms plan
    rw [ite_eq_left rfl,ite_eq_left rfl]
    split
    · rename_i neg
      rw [singleton,singleton,List.map_nil,z,ep,ed,add_zero,Rat.cast_one,one_mul,
        Rat.cast_ofNat,separate hp (by rw [←ed];exact_mod_cast neg) h.positive]
    rename_i h0
    have d0 : 0 ≤ d := by rw [←ed]; exact_mod_cast le_of_not_gt h0
    split
    · rename_i small
      have s0 : 2*d ≤ p := by rw [←ep,←ed]; exact_mod_cast small
      rw [singleton,ep,List.map_nil,z,add_zero,Rat.cast_ofNat,redundant d0 s0 h.positive]
    rename_i large
    have u : p < 2*d := by rw [←ep,←ed]; exact_mod_cast lt_of_not_ge large
    rw [singleton,singleton,List.map_nil,z,Rat.cast_sub (rise a o - a.row) _,ep,ed,
      Rat.cast_one,one_mul,add_zero,adjacent hd u h.positive]

end ExactPrice.Temperatures
end
