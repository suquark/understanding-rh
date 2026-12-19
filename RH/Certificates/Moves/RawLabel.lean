module
public import RH.Certificates.Moves.RawMove
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawLabel
variable {m k : ℕ}

variable {K : Subfield ℂ} (w : ℚ ≃+* K) {A : Type}

def ends : Fin 2 ≃ Bool :=
  ⟨fun i => decide (i = 1),fun b => if b then 1 else 0,by decide,by decide⟩

theorem edge_eq [Finite A] (u : Fin 2 → Grid) (v : Fin k ≃ A) :
    seen w (label u k) = (Raw.edge K (Survey.site (u 0)) (Survey.site (u 1)) A).obj := by
  rw [Raw.edge_label]
  apply label_rename w _ _ ends v
  intro i
  fin_cases i <;> rfl

end Certified.RationalRead.RawLabel
end
