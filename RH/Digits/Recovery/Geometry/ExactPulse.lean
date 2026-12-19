module
public import RH.Digits.Recovery.Geometry.ExactSites
public import RH.Digits.Recovery.Geometry.Defs

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open OAI.NumberTheory.Transcendence.Tensor Resonance
@[expose] public section

def kin (b : ℚ) : Finset Coord :=
  let w := b^5000
  {![-w*b^120, -w],0,![w,w]}

def controller (b : ℚ) : Finset Coord :=
  let z := b^6000
  {![-(3*z),0],![3*z,0],![0,-(4*z)]}

open scoped Classical

variable {q : ℕ} {p : Params q} {b : ℚ}

theorem kin_spec (e : (b:ℝ) = p.B) : (kin b).image point = p.Kinsites := by
  simp only [kin,Finset.image_insert,Finset.image_singleton,point_zero,point_pair,
    Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_zero,e]
  rfl

theorem controller_spec (e : (b:ℝ) = p.B) : (controller b).image point = p.Ssites := by
  simp only [controller,Finset.image_insert,Finset.image_singleton,point_pair,
    Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_zero,Rat.cast_ofNat,e]
  rfl

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
