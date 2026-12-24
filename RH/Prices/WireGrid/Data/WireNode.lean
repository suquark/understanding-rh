-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Cost.Tensor

/-! The product contains one binary wire per occurrence of a pair. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice Finset
open scoped Classical
namespace FiniteStock.WireGrid
variable {I B : Type}

def net (K : Type) [Field K] (l : List (I × I)) : Obj K I :=
  (l.map fun e => (Raw.edge K e.1 e.2 (Fin 2)).obj).prod

section
variable (K : Type) [Field K]

@[simp] lemma net_cons (e : I × I) (l : List (I × I)) :
    net K (e :: l) = (Raw.edge K e.1 e.2 (Fin 2)).obj * net K l := rfl

lemma net_ne (l : List (I × I)) : net K l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons e l ih => exact mul_ne_zero (Raw.edge_ne _ _ _ _) ih

end

end FiniteStock.WireGrid
end
