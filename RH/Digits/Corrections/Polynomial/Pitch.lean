module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.Params
public import RH.Digits.Recovery.Lower.Sector
public import RH.Geometry.Width.Cell

/-!
# The geometry supplied as input to a clock job
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- The geometry (sectors for the bit factor, anchor, and output, and holding polytopes for the
first two) supplied for one clock job. -/
structure Pitch (p : Params) where
  /-- Sector for the bit factor. -/
  Ix : ClockSector
  /-- Sector for the anchor. -/
  Iy : ClockSector
  /-- Output sector. -/
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw
  /-- Holding polytope for the bit and related signals. -/
  Ux : Cell
  /-- Holding polytope for the anchor. -/
  Uy : Cell
  wx : ∀ P, ¬ Ix.interior P → p.Z * ‖P‖ ≤ Ux.support P
  wy : ∀ P, ¬ Iy.interior P → p.M ^ 10 * ‖P‖ ≤ Uy.support P

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
