module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Tactic.DeriveFintype
public import RH.Tensor.Scalars.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import RH.Tensor.Cost.Price
public import RH.Geometry.Integration.Angle

/-! # Planar mean width and products of shared labels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open ArcCost
open scoped RealInnerProductSpace Classical

/-- The planar support function, with value zero for the empty set. -/
def Cap.support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

/-- Half the angular total of this support. -/
def width (S : Finset Plane) : ℝ := amount (Cap.support S)

end OAI.NumberTheory.Transcendence.Tensor.Flat
