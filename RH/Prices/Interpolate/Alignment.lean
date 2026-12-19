module
public import RH.Prices.Interpolate.ThreeRays
public import RH.Prices.Sampling.FitPull

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)}

lemma pull_rows (law : Sheet F id) (f : J → I) :
    Sheet (F.map (fun p x => p (Obj.map f x))) id where
  zero := eventually_map.mpr (law.pull f).zero
  nonneg x := eventually_map.mpr ((law.pull f).nonneg x)
  mul a b := eventually_map.mpr ((law.pull f).mul a b)
  tx h c := eventually_map.mpr ((law.pull f).tx h c)

lemma pull_cap (cap : Bounded F) (f : J → I) :
    Bounded (F.map (fun p x => p (Obj.map f x))) := by
  intro x
  obtain ⟨b,h⟩ := cap (Obj.map f x)
  exact ⟨b,eventually_map.mpr h⟩

end InsertRows
