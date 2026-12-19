module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Basic
public import RH.Coefficients.Bose.Signal

/-! A strict cell is determined by finitely many linear inequalities on the plane. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b

/-- Neither point is strictly right of a cut for which the other is strictly left. -/
def Close (C : Finset Cut) (X Y : Plane) : Prop :=
  ∀ c ∈ C, (⟪c.u,X⟫ ≤ c.b ∧ ⟪c.u,Y⟫ ≤ c.b) ∨
    (c.b ≤ ⟪c.u,X⟫ ∧ c.b ≤ ⟪c.u,Y⟫)

section
variable {C : Finset Cut}

open scoped Classical in
/-- Strict membership in the sign cell, encoded by which cuts we're to the right of. -/
def Fits (s : Set C) (P : Plane) : Prop :=
  ∀ c : C, if c ∈ s then c.val.b < ⟪c.val.u,P⟫ else ⟪c.val.u,P⟫ < c.val.b

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
