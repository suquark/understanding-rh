module
public import RH.Digits.Recovery.Geometry.ExactTips
public import RH.Digits.Recovery.Lower.Localize
import all RH.Digits.Recovery.Lower.Localize

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open OAI.NumberTheory.Transcendence.Tensor

@[expose] public section
def corners (l u b : ℚ) (s : Finset Coord) : Finset Coord :=
  (s ∪ tips b ![-l,1]) ∪ tips b ![u,-1]

end

open scoped Classical

theorem corners_spec (I : ClockSector) {l u : ℚ} (hl : (l:ℝ) = I.lo) (hu : (u:ℝ) = I.hi)
    (b : ℚ) (s : Finset Coord) :
    (corners l u b s).image point = ClockSector.cornerSites I (s.image point) b := by
  have left : point ![-l,1] = ClockSector.line I.lo := by
    ext i; fin_cases i <;> simp [ClockSector.line,point,hl]
  have right : point ![u,-1] = -ClockSector.line I.hi := by
    ext i; fin_cases i <;> simp [ClockSector.line,point,hu]
  rw [corners,Finset.image_union,Finset.image_union,tips_spec,tips_spec,
    left,right,ClockSector.cornerSites]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
