module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.Analysis.Normed.Affine.AddTorsor

public import RH.Geometry.Grid.Geodesic
public import RH.Geometry.Grid.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Set Filter Topology
open scoped Classical

variable {K S : Type} [Field K]

namespace Check

/-- Replacing a zero table by the unit leaves its log price unchanged, and
keeps the whole product live. -/
def liveFactor (x : Obj K S) := if x = 0 then 1 else x

lemma factor_ne (x : Obj K S) : liveFactor x ≠ 0 := by
  unfold liveFactor
  split <;> simp_all

end Check
end OAI.NumberTheory.Transcendence.Schanuel.Cube
