-- Modified for the binary proof. See NOTICE.
module
public import RH.Coefficients.FiniteCuts.Splitting.Registry
public import Mathlib.LinearAlgebra.Matrix.Module
public import RH.Geometry.Width.Width
public import RH.Geometry.Grid.Geodesic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import RH.Digits.Arithmetic.Width
public import RH.Geometry.Width.Generate
public import RH.Digits.Labels.CenteredPrice
public import RH.Digits.Labels.Holds
public import RH.Digits.Labels.Cell
public import Mathlib.Order.Filter.Basic

/-! The input and output of a job use the same label functions.
The line list and all auxiliary polynomial variables are local to the proof. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
def firstCoord : Plane →ₗ[ℝ] ℝ := innerₗ Plane !₂[1,0]

namespace Planar
structure Test (R L X : Type) [CommRing R] where
  T : Catalogue R L X
  K : Set ℝ
  pos : ∀ t ∈ K, 0 < t

end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
