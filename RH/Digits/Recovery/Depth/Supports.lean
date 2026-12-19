module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Depth.SeedDepth
public import RH.Geometry.Reflection.Probes.Model

/-!
# Depth support from holdings
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} [Fact q.Prime] {E : Type} [Nonempty E] (V : View Plane E)

theorem paperDepth.request_band {X : Batch q E} {f : PL} {i : Type} (x : E → i → ZMod q)
    (h : singleBand x f ⊆ X) (a : i) :
    (paperDepth V X).Has ((paperDepth V X).ι (fun e ↦ x e a)) f :=
  ⟨1, Rule.request (h (singleBand_mem _ _ _))⟩

/-- Holdings over a cell supply depth given by its support function,
after any probe stack. -/
theorem paperDepth.supports (X : Batch q E) :
    (paperDepth V X).Supports V := by
  intro K x hx
  refine Depth.cover_finset (s := K.vertices) (g := fun a P ↦ ⟪a, P⟫)
    (fun _ ha ↦ ⟨0, Rule.holds (hx _ (K.vertices_subset ha))⟩) ?_
  intro P _
  rw [K.support_eq]
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun z ↦ ⟪z, P⟫)
  exact ⟨a, ha, he.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
