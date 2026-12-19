module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Layout.Layout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Plane, bit length of a format, and half of a triangle perimeter. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

end OAI.NumberTheory.Transcendence.Tensor
