import RH.Digits.Holdings.BinaryLeft
import RH.Digits.Assembly.WholeTable
import RH.Digits.Labels.BinaryAnglesAll

/-! The projection forgets the chosen share and keeps the seed at
that position. Its unreduced integer is held at the left auxiliary site. -/
noncomputable section
namespace UniformDigits.Whole.End
open BinaryCompute OAI.NumberTheory.ExtendedRiemannHypothesis
open BinaryAngles (Idx)
open BinaryView (leftSite)
variable (v : Params) (n : ℕ)

def x (i : Idx v n) (a : Assign v n) : ℤ := (proj v n i.1 a).1.signal i.2

theorem x_left (i : Idx v n) :
    (table v n).center.Holds (leftSite v) (x v n i) :=
  (BinaryView.signal_left (atPosition v i.1) n i.2).pull_center
    (f:=fun a => (proj v n i.1 a).1) (fun _ _ _ h => (raw_le v n i.1 h.1).1)

end UniformDigits.Whole.End
end
