module
public import RH.Prices.WireGrid.Second.EndData

/-! The four kinds of fixed inputs. Each entry requires the indicated
power in the menu. The same tensor may occur with several quotes. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace FiniteStock.Shifts.Second
/-- The fixed powers can be checked from the raw tensor and rational
data before importing order relations, derivations or price rules. -/
structure Inputs (K ι I : Type) [Field K] [Fintype ι] (n : ℕ) where
  Q : Finset (Obj K ι × ℚ)
  a : ι → ι
  r : ℚ
  τ : ℚ
  b : ℕ
  table : Chart ι I n

variable {K ι I S : Type} [Field K]
  [Fintype ι] {n : ℕ}

abbrev Input (t : Inputs K ι I n) := ↥t.Q × Slots ι n × Slots ι n

abbrev Item (t : Inputs K ι I n) := Input t ⊕ (Input t ⊕ ((I × I) ⊕ (Option I × Far.End ι)))

def factor (t : Inputs K ι I n) (k : Base ι I → S) : Item t → Obj K S :=
  let g := fun x => k (.inl (some x))
  Sum.elim (fun b => Obj.map (g ∘ t.table.cell b.2.1 b.2.2) b.1.val.1)
    (Sum.elim (fun b => Obj.map (g ∘ t.table.cell b.2.1 b.2.2 ∘ t.a) b.1.val.1)
      (Sum.elim (fun xy => (Raw.edge K (g xy.1) (g xy.2) (Fin 2)).obj)
        (fun xv => (Raw.edge K (k (.inl xv.1)) (k (.inr xv.2)) (Fin 2)).obj)))

def amount (t : Inputs K ι I n) (A : Arms ι I) : Item t → ℚ :=
  Sum.elim (fun b => b.1.val.2 + 1)
    (Sum.elim (fun b => (t.b:ℚ)*(b.1.val.2 + t.τ/2))
      (Sum.elim (fun xy => t.table.wire xy.1 xy.2 - t.r)
        (fun xv => A.rho xv.1 xv.2)))

def Supply (t : Inputs K ι I n) (A : Arms ι I) (k : Base ι I → S)
    (V : Set (Obj K S)) (ρ : ℚ) : Prop :=
  ∀ j : Item t, (factor t k j)^⌈ρ / amount t A j⌉₊ ∈ V

end FiniteStock.Shifts.Second
end
