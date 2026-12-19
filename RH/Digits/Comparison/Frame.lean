module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Comparison.Aperture
public import RH.Digits.Comparison.Gain
public import RH.Digits.Labels.Mask

/-!
# Geometry specification for sharing the difference

See Section "Sharing the difference" (a:chosenprofile). The output is
held at a set of anchors. The shares of a difference are held at further
sites, giving a read profile.

We specify the geometry by
* profile constraints (the digit theorem can be applied);
* a lower bound on the width gain at `finalSite`;
* an integral lower bound useful for read cost on an independent label held
  at the anchors;
* a dichotomy to help verify the tag condition on the output.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory
open scoped RealInnerProductSpace

/-- Sites. (Copies at zero implicit.) -/
structure ReadFrame where
  /-- Where the output is held. -/
  anchors : Finset Plane
  /-- Where shares are held. -/
  shares : Fin 3 → Finset Plane

namespace ReadFrame

variable (r : ReadFrame)

/-- Cell for output. -/
def cell : Cell := Cell.hull r.anchors

/-- Read profile. -/
def F : Profile := Profile.mask r.shares

/-- Specification of the geometry. -/
structure Good : Prop where
  aperture_profile : ApertureProfile r.F
  width : r.cell.width + apertureMass / 100 ≤ (r.cell ⊔ Cell.seg finalSite).width
  integral : apertureMass ≤
    (r.F ⊔ Profile.span r.anchors).mass - (Profile.span r.anchors).mass
  /-- If anchors don't already give the tags on the output, then we
  are in the sector where the digit theorem supplies tags, and the
  shares are placed to give tags too. -/
  placement (x : Plane) (hs : x 0 = 1) :
    (∃ u ∈ r.anchors, 3 / 4 < ⟪u,x⟫) ∨
    (x ∈ aperturePlus ∧ ∀ i, ∃ u ∈ r.shares i, 3 / 4 < ⟪u,x⟫)

end ReadFrame
end OAI.NumberTheory.ExtendedRiemannHypothesis
