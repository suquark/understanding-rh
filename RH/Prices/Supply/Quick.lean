module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Boundary
public import RH.Prices.Height.UniformBounds
public import RH.Prices.Height.Defect
public import RH.Prices.Derivation.Edges
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor TensorPrice
open scoped Classical
variable {K S ι B : Type} [Field K]

abbrev Device.retag (d : Device K ι B) (k : S → ι) : Device K S B :=
  { d with tile := fun i => d.tile i ∘ k }

lemma Device.move_eq (d : Device K ι B) (k : S → ι) (i) (T) :
    d.place i (Obj.map k T) = (d.retag k).place i T := Obj.map_map ..

end OAI.NumberTheory.Transcendence.Schanuel.Cube
