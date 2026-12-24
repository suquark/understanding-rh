import RH.Digits.Correction.BinaryReadOutput
import RH.Digits.Correction.WeightRead
import RH.Digits.Holdings.OrderedPlane

/-! The auxiliary label can be joined after the initial holdings.
The price is always taken over the fixed field with two elements. -/
namespace UniformDigits.Weight.Read
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter
open BinaryCompute (Params)
open BinaryRead (plane speed speed_eq atBase two Available)
noncomputable section

variable {Ω : Type*} {μ : Filter Ω} {I : Type}
  {J : Ice μ (ZMod 2)} {V W : View Plane I} {v : Params}
  {w : I → OneCompute.Input} {t : I → OneCompute.Fan}

theorem pair {before : V ≤ W} (b : Bool)
    (u : Holds v (BinaryChoice.Order.chart b (plane J v before)) w t)
    (aux : Available J W (Cell.seg (speed v)) (fun i => ((w i).A : ℤ))) :
    Available J W (Cell.seg axis) (fun i => Program.e v (w i) (t i) % (2 * Program.den v)) := by
  have eq := speed_eq (J:=J) (v:=v) before
  rw [OneHold.binarySpeed] at eq
  have tap : (BinaryChoice.Order.reads b (atBase J W (two v))).read
      (OneHold.binarySpeed (BinaryChoice.Order.chart b (plane J v before)) (OneLine.Scale.ofInput v))
      (fun i => ((w i).A : ℤ)) := by
    rw [OneHold.binarySpeed, BinaryChoice.Order.chart_axis, eq]
    exact aux
  have result := u.read_residue tap
  rw [OneHold.dest, BinaryChoice.Order.chart_axis] at result
  exact result

end
end UniformDigits.Weight.Read
