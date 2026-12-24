module
public import RH.Tensor.Repeat.Products
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks
open Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype K]
  [DecidableEq K]

def allowed (Y : J → I → ℤ) (q : ℕ) (v : (K → I) → ℤ) :=
  ∃ s : Finset K, s.card ≤ q ∧ ∃ (z : K → I) (y : K → J),
    v = word (mix s (fun i => Pi.single (z i) 1) (Y ∘ y))

def piece (Y : J → I → ℤ) (s : Finset K) : Finset ((K → I) → ℤ) := by
  classical
  exact univ.image fun u : (↥s → I) × (K → J) =>
    word fun i => if h : i ∈ s then Pi.single (u.1 ⟨i,h⟩) 1 else Y (u.2 i)

def products (K : Type) [Fintype K] [DecidableEq K] (Y : J → I → ℤ) (q : ℕ) :
    Finset ((K → I) → ℤ) := by
  classical
  exact (univ.filter (fun s : Finset K => s.card ≤ q)).biUnion (piece Y)

lemma mem_products (Y : J → I → ℤ) (q : ℕ) (v : (K → I) → ℤ) :
    v ∈ products K Y q ↔ allowed Y q v := by
  classical
  simp only [products, piece, mem_biUnion, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨s,hs,⟨u,y⟩,rfl⟩
    refine ⟨s,hs,(fun i => if h : i ∈ s then u ⟨i,h⟩ else Classical.arbitrary I),y,?_⟩
    congr 1
    funext i
    by_cases h : i ∈ s <;> simp [mix,h]
  · rintro ⟨s,hs,z,y,rfl⟩
    refine ⟨s,hs,⟨fun i => z i,y⟩,?_⟩
    congr 1

lemma card_products (Y : J → I → ℤ) (q : ℕ) :
    (products K Y q).card ≤ 2 ^ Fintype.card K * (Fintype.card I ^ q * Fintype.card J ^ Fintype.card K) := by
  classical
  let T := univ.filter fun s : Finset K => s.card ≤ q
  have ht : T.card ≤ 2 ^ Fintype.card K := by
    simpa using (card_filter_le (univ : Finset (Finset K)) (fun s => s.card ≤ q))
  unfold products
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _s ∈ T, (Fintype.card I ^ q * Fintype.card J ^ Fintype.card K) := by
      apply sum_le_sum
      intro s hs
      have hq := (mem_filter.mp hs).2
      unfold piece
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos hq)
    _ = T.card * (Fintype.card I ^ q * Fintype.card J ^ Fintype.card K) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ht

end TensorBlocks
