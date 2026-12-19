module
public import RH.Bounds.PrimePowers.Low.Net
public import RH.Bounds.PrimePowers.High.Tents
import all RH.Bounds.PrimePowers.High.Tents
import all RH.Bounds.PrimePowers.Low.Near
import all RH.Bounds.PrimePowers.Low.Net

/-! A finite description of the slopes alone. The scale of an individual
sensor changes its intercepts, but does not change the positions read. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
namespace ExactPrice.Offset

structure Slopes (t : Tent) where
  head : t.I → ℚ
  row : ℚ
  side : t.J → ℚ
  head_eq : ∀ i, (head i:ℝ) = (t.head i).a
  row_eq : (row:ℝ) = t.row.a
  side_eq : ∀ j, (side j:ℝ) = (t.side j).a

namespace Slopes
variable {t : Tent} (v : Slopes t)

def lower (x : ℝ) : Slopes (t.lower x) :=
  ⟨v.head,v.row,v.side,v.head_eq,v.row_eq,v.side_eq⟩

def branch : Option t.J → ℚ
  | none => v.row
  | some j => v.side j

theorem branch_eq (j : Option t.J) : (v.branch j:ℝ) = (t.branch j).a := by
  cases j with
  | none => exact v.row_eq
  | some j => exact v.side_eq j

def depth : High.Stage → ℚ
  | .first => 1/2
  | .second => 1/5
  | .third => 1/16

theorem depth_eq (j : High.Stage) : (depth j:ℝ) = j.depth := by
  cases j <;> simp [depth,High.Stage.depth]

def first (η w : ℚ) : ℚ × ℚ := ((1+3*η)*w,w/η)

end Slopes
end ExactPrice.Offset
end

section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
namespace ExactPrice.Offset.Slopes

@[macro_inline] def straight {a C s : ℝ} (ha : 0 < a) (hc : a < C) (hs : 0 < s)
    (b c : ℚ) (hb : (b:ℝ) = a) (he : (c:ℝ) = C) :
    Slopes (Tent.near ha hc hs) where
  head _ := b+c
  row := b-c
  side _ := 0
  head_eq _ := by rw [Rat.cast_add,hb,he]; rfl
  row_eq := by rw [Rat.cast_sub,hb,he]; rfl
  side_eq j := Empty.elim j

@[macro_inline] def high (r : High.Radius) (b : High.Batch) (speed : ℚ)
    (h : (speed:ℝ) = 4 / r.outer) : Slopes (High.shape r b) := by
  unfold High.shape
  exact straight _ _ _ (depth b.stage) speed (depth_eq b.stage) h

def low (r : LowSensors.Resolution) {B : Primes.Band} {v : ℝ} (hv : 0 < v)
    (i : r.Index B) (η w : ℚ) (hη : (η:ℝ) = r.η) (hw : (w:ℝ) = v) :
    Slopes (r.tent hv i) := by
  unfold LowSensors.Resolution.tent
  exact straight _ _ _ (first η w).1 (first η w).2
    (by change ((((1+3*η)*w):ℚ):ℝ) = _; push_cast; rw [hη,hw]) (by change ((w/η:ℚ):ℝ) = _; rw [Rat.cast_div,hη,hw])

end ExactPrice.Offset.Slopes
end
