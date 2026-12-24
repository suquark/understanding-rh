import RH.Digits.Holdings.BinaryChoiceView

/-! Both endpoint cuts start from the same integer and the same sites. -/
noncomputable section

namespace UniformDigits.Weight.Table
open BinaryChoice (Geometry division lo hi)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {I : Type} {D : OneBox.Layout}

/-- A,B are the two sets of tips for the lower endpoint. A',B' serve
the upper endpoint. Only the two independent indices root,left occur. -/
def thirds (S A B A' B' : Finset Plane) (x : I → ℤ) (t : I → OneCompute.Cuts) :
    View Plane I :=
  division S A' B' x (fun i => (t i).root) ⊔
  division S A B x (fun i => (t i).left)

end UniformDigits.Weight.Table
end
