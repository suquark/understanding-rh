module
public import RH.Digits.Recovery.Geometry.ExactSites
public import RH.Digits.Recovery.Splitting.Wall
import all RH.Digits.Recovery.Splitting.Wall

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open OAI.NumberTheory.Transcendence.Tensor

@[expose] public section

def unit (v : Coord) : Coord := (max |v 0| |v 1|)⁻¹ • v

def coefficient (v : Coord) : ℚ := 4/(|(unit v) 0|+|(unit v) 1|)-1

def along (q : ℚ) (v : Coord) : Coord := q^210 • -unit v

def across (q : ℚ) (v : Coord) : Coord :=
  q^10 • (coefficient v • ![(unit v) 1,-(unit v) 0])

def tips (q : ℚ) (v : Coord) : Finset Coord :=
  {along q v + across q v, along q v - across q v}

end

private theorem unit_spec (v : Coord) : point (unit v) = Fan.unitBox (point v) := by
  rw [unit,point_smul,Rat.cast_inv,Rat.cast_max,Rat.cast_abs,Rat.cast_abs]
  rfl

private theorem coefficient_spec (v : Coord) :
    (coefficient v:ℝ) = Fan.factor (point v) := by
  rw [Fan.factor,← unit_spec,Fan.length₁,coefficient]
  push_cast
  rfl

private theorem along_spec (q : ℚ) (v : Coord) :
    point (along q v) = Fan.axial q (point v) := by
  rw [along,point_smul,point_neg,unit_spec,Rat.cast_pow]
  rfl

private theorem across_spec (q : ℚ) (v : Coord) :
    point (across q v) = Fan.transverse q (point v) := by
  rw [across,point_smul,point_smul,point_pair,Rat.cast_neg,Rat.cast_pow,
    coefficient_spec,Fan.transverse,← unit_spec]
  rfl

open scoped Classical

public theorem tips_spec (q : ℚ) (v : Coord) :
    (tips q v).image point = Fan.tips q (point v) := by
  rw [tips,Fan.tips,Finset.image_insert,Finset.image_singleton,point_add,point_sub,
    along_spec,across_spec]

public theorem Rational.tips {v : Plane} (h : Rational v) (q : ℚ) :
    Printed (Fan.tips q v) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,tips_spec q x⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
