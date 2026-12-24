import RH.Digits.Fans.BinaryChoicePass

/-! The two output rays of each pair are the same in the geometric
proof and in the integer computation. -/
namespace UniformDigits.BinaryConvex
open BinaryCompute (Params Rank)
open BinaryChoice (layout cell)
open BinaryProfile (atBase)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell)
noncomputable section
variable (v : Params)

theorem two : (layout v).q = 2 := by
  change ((v.q:ℤ):ℝ) = 2
  rw [Int.cast_natCast,v.binary]
  norm_num

theorem chi : (layout v).layout.χ = (atBase v.B v.precision_min).χ := rfl

theorem lo_eq (f : (layout v).layout.Fan) :
    BinaryChoice.lo f =
      (1/2+2*(atBase v.B v.precision_min).χ)*f.a +
      (1/2-2*(atBase v.B v.precision_min).χ)*f.b := by
  rw [BinaryChoice.lo,Boxes.Layout.Fan.slope,OneBox.Layout.lowerFrac,two,chi]
  ring

theorem hi_eq (f : (layout v).layout.Fan) :
    BinaryChoice.hi f =
      (1/2-2*(atBase v.B v.precision_min).χ)*f.a +
      (1/2+2*(atBase v.B v.precision_min).χ)*f.b := by
  rw [BinaryChoice.hi,Boxes.Layout.Fan.slope,OneBox.Layout.upperFrac,two,chi]
  ring

open BinaryChoice (bin fan chosen lo hi)
open BinaryCompute (Lhs Rhs xRank yRank)

variable (b : Bool) (x : Lhs v) (y : Rhs v)

theorem chosen_lo :
    lo (chosen v b x y).fan =
      (1/2+2*(atBase v.B v.precision_min).χ)*(bin v (xRank v b x)).hi +
      (1/2-2*(atBase v.B v.precision_min).χ)*(bin v (yRank v b y)).lo :=
  lo_eq v (fan v b x y)

theorem chosen_hi :
    hi (chosen v b x y).fan =
      (1/2-2*(atBase v.B v.precision_min).χ)*(bin v (xRank v b x)).hi +
      (1/2+2*(atBase v.B v.precision_min).χ)*(bin v (yRank v b y)).lo :=
  hi_eq v (fan v b x y)

end
end UniformDigits.BinaryConvex
