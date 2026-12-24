module
public import RH.Prices.WireGrid.First.ShiftChart
public import RH.Prices.WireGrid.Average.CubeFinal

/-! A column is a tuple of cyclic coordinates. Use one generator per
direction. Multiplication of shifts means coordinatewise addition. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts

variable {E : Type} {n : ℕ}

abbrev Translations (E : Type) (n : ℕ) := Multiplicative (Index E n)

def unitStep (e : E) : Translations E n :=
  Multiplicative.ofAdd (fun i => if i = e then 1 else 0)

lemma rotate (e : E) (g : Translations E n) :
    (unitStep e * g).toAdd = cycle e g.toAdd := by
  funext i
  rw [toAdd_mul,Pi.add_apply,cycle_apply]
  change (if i = e then 1 else 0) + g.toAdd i = _
  split <;> simp [add_comm]

open Fin.NatCast

lemma period (e : E) : (unitStep e : Translations E n) ^ (n+1) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  funext i
  change (n+1) • (if i = e then (1 : Fin (n+1)) else 0) = 0
  split
  · rw [nsmul_one,Fin.natCast_self]
  · rw [smul_zero]

lemma directions [Fintype E] (g : Translations E n) :
    (∏ e, (unitStep e : Translations E n) ^ (g.toAdd e).val) = g := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  funext i
  simp only [Finset.sum_apply,toAdd_pow,Pi.smul_apply]
  change (∑ e, (g.toAdd e).val • (if i = e then (1 : Fin (n+1)) else 0)) = _
  simp only [smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [nsmul_one,Fin.cast_val_eq_self]

end FiniteStock.Shifts
end
