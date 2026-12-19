import RH.Geometry.Reflection.Geometry.TriLower
import RH.Tensor.Layout.Geometry
import Mathlib.Tactic.Module

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror
open FiniteMirror (ax CheckShape)
open FiniteMirror.CheckShape Flat.Cap
open scoped Classical
noncomputable section
namespace FiniteReflection
lemma bisect (x : Plane) :
    2*dist tip (center x) = dist tip x ∧ 2*dist (center x) x = dist tip x := by
  have eq (u v : Plane) (h : (2:ℝ) • (u - v) = tip - x) : 2*dist u v = dist tip x := by
    rw [dist_eq_norm,dist_eq_norm,←h,norm_smul]; norm_num
  constructor <;> apply eq <;> unfold center <;> module

end FiniteReflection
