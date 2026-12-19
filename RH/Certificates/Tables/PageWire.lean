module
public import RH.Certificates.Tables.PageTask

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

/-- A mixed-radix index labels one entry of the 3 by 3 identity. -/
def wireIndex : Fin 9 ≃ (Fin 3 × Fin 3) := (@finProdFinEquiv 3 3).symm

def gridWire (a b : Grid) : RawCode where
  n := 9
  m := 2
  site i := if i = 0 then a else b
  color i k := if i = 0 then (wireIndex k).1.val else (wireIndex k).2.val
  coeff k := if (wireIndex k).1 = (wireIndex k).2 then 1 else 0
  ok := by
    constructor
    · intro x y h
      apply wireIndex.injective
      exact Prod.ext (Fin.ext (h 0)) (Fin.ext (h 1))
    · intro _ f
      refine ⟨wireIndex.symm ((wireIndex (f 0)).1, (wireIndex (f 1)).2),?_⟩
      intro i
      fin_cases i <;> simp

theorem gridWire_eq {K : Subfield ℂ} (w : ℚ ≃+* K) (a b : Grid) :
    Watch.place ((gridWire a b).obj w) = segment K (Survey.site a, Survey.site b) := by
  refine Raw.obj_eq.mpr (.inl ⟨wireIndex,?_,?_⟩)
  · intro p i j hij
    exact ⟨fun h => Fin.ext (hij a h.symm (0:Fin 2) rfl),fun h => Fin.ext (hij b h.symm (1:Fin 2) rfl)⟩
  · intro k
    change w (if (wireIndex k).1 = (wireIndex k).2 then 1 else 0) =
      Tensor.wire (Fin 3) K (wireIndex k)
    by_cases h : (wireIndex k).1 = (wireIndex k).2 <;> simp [h, Tensor.wire]

end Certified.RationalRead
end
