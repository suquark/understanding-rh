module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Transfer.Cuts

/-!
# Index the pieces by the sign tables of actual planar points

The strict test puts ties on the side containing the origin. No general
position assumption is needed. Only the price estimate needs to choose
a clause at a particular point. The bounds on each chosen clause apply
at all points of the plane.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical

def sign (C : Finset Cut) (x : Plane) : Set C :=
  {c | c.val.b < ⟪c.val.u, x⟫}

abbrev Region (C : Finset Cut) := ↥(Set.range (sign C))

def central (C : Finset Cut) : Region C :=
  ⟨∅, 0, by ext i; simp [sign,not_lt_of_ge i.val.pos.le]⟩

instance regionFintype (C : Finset Cut) : Fintype (Region C) :=
  Fintype.ofFinite _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
