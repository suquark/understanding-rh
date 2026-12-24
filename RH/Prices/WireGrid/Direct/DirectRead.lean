module
public import RH.Prices.WireGrid.Direct.DirectTariff
public import RH.Prices.WireGrid.First.ShiftTicket
public import RH.Prices.WireGrid.Second.CableSlots

/-! One column places all the sites of the cell at their quoted sites.
Every other column puts the entire cell at one site. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical

namespace FiniteStock.Direct
open Shifts
variable {K ι I S T P : Type} [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K]
  {n : ℕ}

def Read (t : Ticket K ι I n) (g : I → T) (d : Tariff K S) (χ : P → T → S) : Prop :=
  ∃ p : P, (∀ q, q ≠ p → ∃ z, χ q ∘ g = fun _ => z) ∧
  (∀ y ∈ t.Q, ∀ j i, Affordable d (Obj.map (χ p ∘ g ∘ t.table.cell j i) y.1) ((y.2:ℝ)+1)) ∧
  (∀ y ∈ t.Q, ∀ j i, Affordable d (Obj.map (χ p ∘ g ∘ t.table.cell j i ∘ t.a) y.1)
    (t.b*((y.2:ℝ)+t.τ/2))) ∧
  ∀ x y, Affordable d (Raw.edge K (χ p (g x)) (χ p (g y)) (Fin 2)).obj
    ((t.table.wire x y:ℝ)-t.r)

end FiniteStock.Direct

namespace FiniteStock.Shifts.Second.Cable
open Direct
variable {K ι I S : Type} [Field K] [Fintype ι] [Nonempty ι] [Fintype I]
  [NumberField K] [TensorHeight.Rows K] {n m : ℕ}

lemma read (t : Ticket K ι I n) (A : Arms ι I) (f : Base ι I → S) (c : Copy ι m) :
    Direct.Read t (put S t.table c) (tariff t.fixed A f) (χ (m:=m) f) := by
  let p := c.2 special
  have eq := active f t.table c (p:=p) rfl
  refine ⟨p,fun _ h => idle f t.table c h,?_,?_,?_⟩
  · intro y hy j i
    rw [← Function.comp_assoc,eq]
    have h := Affordable.input (tariff t.fixed A f) (.inl (⟨y,hy⟩,j,i) : Item t.fixed)
    change Affordable _ _ (((y.2+1:ℚ):ℝ)) at h
    rw [Rat.cast_add,Rat.cast_one] at h
    exact h
  · intro y hy j i
    rw [← Function.comp_assoc,eq]
    have h := Affordable.input (tariff t.fixed A f) (.inr (.inl (⟨y,hy⟩,j,i)) : Item t.fixed)
    change Affordable _ _ ((((t.b:ℚ)*(y.2+t.τ/2):ℚ):ℝ)) at h
    push_cast at h
    exact h
  · intro x y
    rw [show χ f p (put S t.table c x) = f (.inl (some x)) from congrFun eq x,
      show χ f p (put S t.table c y) = f (.inl (some y)) from congrFun eq y]
    have h := Affordable.input (tariff t.fixed A f) (.inr (.inr (.inl (x,y))) : Item t.fixed)
    change Affordable _ _ (((t.table.wire x y-t.r:ℚ):ℝ)) at h
    rw [Rat.cast_sub] at h
    exact h

end FiniteStock.Shifts.Second.Cable
end
