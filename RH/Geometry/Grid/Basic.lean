module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Sum
public import RH.Tensor.Cost.Retract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor
open TensorPrice
open Filter Topology
open scoped Classical BigOperators

variable {K S : Type} [Field K]

/--
The fine device. For a boundary B. Some hidden sites, tiles placed on
hidden sites and a scaffold tensor.
-/
structure Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  scaffold : Raw K (B ⊕ X)
  live : scaffold.obj ≠ 0

attribute [instance] Device.tiles Device.hidden

def Device.place {B : Type} (d : Device K S B) (i : d.Tile) :
    Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)

/-- Record each binary shared label of the scaffold once. -/
def BinaryProduct (x : Obj K S) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Fintype.card I ≤ n) (F : I → Obj K S),
    x = ∏ i, F i ∧ ∀ i, ∃ (D : Type) (_ : Finite D) (g : D → S),
      F i = (Raw.label K g (Fin 2)).obj

end OAI.NumberTheory.Transcendence.Schanuel.Cube
