import RH.Digits.Fans.BinaryChoicePass
import RH.Digits.Fans.BinaryComputeSeed

/-! Each square proof sums over its full fan. The finite integer
program enumerates just the passing pairs in lexicographic order. -/
namespace UniformDigits.BinaryConvex

open BinaryCompute
open BinaryChoice (bin)
variable (v : Params) (b : Bool)

/-- Embedding of the positions actually computed into the full pair of ranks. -/
def pairRanks (k : Slot v) : Rank v × Rank v :=
  (xRank v b (indices v k).1, yRank v b (indices v k).2)

theorem pairRanks_injective : Function.Injective (pairRanks v b) := by
  intro i j h
  apply (indices v).injective
  exact Prod.ext (BinaryChoice.x_injective v b (congrArg Prod.fst h))
    (BinaryChoice.y_injective v b (congrArg Prod.snd h))

theorem pairRanks_range (i j : Rank v) :
    (i,j) ∈ Set.range (pairRanks v b) ↔
      (BinaryChoice.grid v).pass b (bin v i) (bin v j) := by
  rw [BinaryChoice.pass]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨(indices v k).1,(indices v k).2,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩
  · rintro ⟨x,y,rfl,rfl⟩
    exact ⟨(indices v).symm (x,y), by rw [pairRanks,Equiv.apply_symm_apply]⟩

theorem reindex {A : Type*} [AddCommMonoid A]
    (f : Rank v → Rank v → A) (g : Slot v → A)
    (omitted : ∀ i j, ¬ (BinaryChoice.grid v).pass b (bin v i) (bin v j) → f i j = 0)
    (agree : ∀ k : Slot v, f (xRank v b (indices v k).1) (yRank v b (indices v k).2) = g k) :
    (∑ i, ∑ j, f i j) = ∑ k, g k := by
  have t := Fintype.sum_of_injective (pairRanks v b) (pairRanks_injective v b) g
    (fun z => f z.1 z.2) (fun z hz =>
      omitted _ _ fun h => hz ((pairRanks_range v b z.1 z.2).mpr h))
    (fun k => (agree k).symm)
  rw [Fintype.sum_prod_type] at t
  exact t.symm

end UniformDigits.BinaryConvex
