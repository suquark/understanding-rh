module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Square
public import RH.Geometry.Grid.Plane
import RH.Tensor.Diagonal.Final
import RH.Tensor.Grammar.GrammarStep
import RH.Tensor.Simulation.HostSimulate
import RH.Tensor.Planar.PatchFinish
import RH.Tensor.Simulation.PhaseA
import RH.Tensor.Simulation.PhaseBOutput
import RH.Tensor.Separation.SeparatorConstruction
import RH.Tensor.Separation.SeparatorMeso
import RH.Tensor.Separation.SeparatorNumeric
import RH.Tensor.Separation.SeparatorTree
import RH.Tensor.Edges.Crossing

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem denom_pos (n : ℕ) : 0 < branchDenom n := Nat.succ_pos _

open TensorPrice.Square

/-- Each round supplies two block counts for the prescribed multiple. -/
def trialBlocks (m step lower : ℕ) : List ℕ :=
  let s := trialScale m step lower
  let rounds := List.range s.T
  rounds.map (wireBlocks m step s 100) ++ rounds.map (wireBlocks m step s 10000)

private theorem noCrossing (step lower : ℕ) (hp : 0 < step)
    (ok : ∀ a ∈ trialBlocks cutSize step lower, lower ≤ a →
      let D := branchDenom (4 * Separator.cutCap (12 * 2^(cutSize+1)))
      Patch.Layer D (needed cutSize) (D*step*a)) :
    False := by
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.paired_calls meso
  apply NoCrossing.of_two_cuts Host.assemble_gates phaseA Recut.grouped
  apply Patch.Ready.twoCuts cutSize step lower hp
  intro t ht r hr
  apply ok
  rcases ht with rfl|rfl
  · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_range.mpr hr)))
  · exact List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_range.mpr hr)))

public def inputD : ℕ := branchDenom (4 * Separator.cutCap (12 * 2^(cutSize+1)))
public def inputR : ℕ := needed cutSize

public theorem inputD_pos : 0 < inputD := denom_pos _

public theorem inputFailures : TensorPrice.Square.Failures inputD inputR := by
  intro step hp start
  obtain ⟨a,_,_,lt,miss⟩ := failure_on (denom_pos _) hp start _ (noCrossing _ _ hp)
  exact ⟨a,lt.le,miss⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
