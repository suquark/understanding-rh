module
public import RH.Prices.WireGrid.Second.EndLine
public import RH.Prices.WireGrid.Second.EndData

/-! A transverse index and a position on its line specify one cell.
Each cell contributes its entire menu once, regardless of coincidences
among the ends of different lines. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Finset
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second
open WireGrid
variable {K ι T : Type} [Field K] [Fintype ι] {m : ℕ}

lemma card_face (e : ι × ι) (m : ℕ) :
    Fintype.card (Face e m) = (m+1)^(Fintype.card (ι × ι)-1) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  have cnt := Fintype.card_subtype_compl (fun d : ι × ι => d=e)
  rw [Fintype.card_subtype_eq] at cnt
  rw [show Fintype.card {d : ι × ι // d ≠ e} = _ from cnt]

lemma prod_cells (e : ι × ι) {M : Type*} [CommMonoid M] (f : Cell ι m → M) :
    (∏ c, f c) = ∏ j : Face e m, ∏ k : Fin (m+1), f (line e j k) := by
  let cut : (Face e m × Fin (m+1)) ≃ Cell ι m := {
    toFun := fun p => line e p.1 p.2
    invFun := fun c => (fun d => c d.val, c e)
    left_inv := by
      rintro ⟨j,k⟩
      exact Prod.ext (funext fun d => by simp [line,d.property]) (by simp [line])
    right_inv := by
      intro c
      funext d
      by_cases h : d=e <;> simp [line,h] }
  rw [← cut.prod_comp f, Fintype.prod_prod_type]
  rfl

lemma net_all (x y : ι × ι → T) :
    net K ((univ : Finset (ι × ι)).toList.map fun e => (x e,y e)) =
      ∏ e, bit K (x e) (y e) := by
  rw [net,List.map_map,← List.prod_toFinset _ (nodup_toList _),toList_toFinset]
  rfl

end FiniteStock.Shifts.Second
end
