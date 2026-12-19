module

public import RH.Digits.Recovery.Geometry.ExactSites
public import RH.Digits.Comparison.FrameExistence
import all RH.Digits.Comparison.FrameExistence

/-! Coordinates for the two anchors and their three corresponding read sites. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
open ExactSites (Coord point Printed)

def anchorA (N : ℕ) : Coord := (20 + 8 * (N : ℚ)) • ![2,-1]
def anchorB (N : ℕ) : Coord := (20 + 8 * (N : ℚ)) • ![-3,1]

def anchorsQ (N : ℕ) : Finset Coord := {anchorA N,anchorB N}
def shareQ (N : ℕ) : Fin 3 → Coord :=
  ![![1,0], (2 : ℚ) • ![1,0] - anchorA N, (2 : ℚ) • ![1,0] - anchorB N]

open scoped Classical

theorem anchorsQ_exact (N : ℕ) :
    (anchorsQ N).image point = (atDepth N).anchors := by
  simp only [anchorsQ,anchorA,anchorB,atDepth,frame,a,b,Finset.image_insert,
    Finset.image_singleton,ExactSites.point_smul,ExactSites.point_pair]
  push_cast
  rfl

theorem shareQ_exact (N : ℕ) (i : Fin 3) :
    ({shareQ N i} : Finset Coord).image point = (atDepth N).shares i := by
  fin_cases i <;>
    simp [shareQ,anchorA,anchorB,atDepth,frame,tip,a,b,axis] <;>
    ext j <;> fin_cases j <;> simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
