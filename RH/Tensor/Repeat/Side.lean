module
public import RH.Tensor.Comparison.Square
public import RH.Tensor.Repeat.Repeat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks.Side
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Diagonal Crossing Square Finset
open scoped Classical

variable {n k : ℕ}

def IsRow (v : I n → ℤ) := ∃ t : Term n, Patch.EntryBits t 0 ∧ row t = v

lemma point (x : I n) : IsRow (Pi.single x 1) := by
  let sel (u : Label n) : Table n 0 0 := fun a _ _ => if a = u then 1 else 0
  have bound (u) : ∀ a i j, |sel u a i j| ≤ 2^0 := by
    intro a i j
    unfold sel
    split <;> simp
  refine ⟨⟨0,0,by omega,sel x.1.1,sel x.2.1,sel x.1.2,sel x.2.2⟩,
    ⟨bound _,bound _,bound _,bound _⟩,?_⟩
  funext z
  rw [Pi.single_apply]
  have hu : ∀ f : Label 0 → ℤ, (∑ i, f i) = f ⟨0,by decide⟩ := by
    intro f
    exact sum_eq_single _ (fun i _ h => False.elim (h (Fin.ext (by unfold Label at *; omega))))
      (fun h => False.elim (h (mem_univ _)))
  simp only [row,Term.contract,hu,sel,Prod.ext_iff,ite_mul,mul_ite,one_mul,zero_mul]
  split_ifs <;> simp_all

def chunks (k n : ℕ) : Label (k*n) ≃ (Fin k → Label n) :=
  Fintype.equivOfCardEq (by simp [Label,←pow_mul,Nat.mul_comm k n])

def cutI (k n : ℕ) : I (k*n) ≃ (Fin k → I n) :=
  let t := ((chunks k n).prodCongr (chunks k n)).trans
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Label n) (fun _ => Label n)).symm
  (t.prodCongr t).trans
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Label n × Label n) (fun _ => Label n × Label n)).symm

lemma cutY (x : I (k*n)) : Y x = word (fun _ => Y) (cutI k n x) := by
  change Y x = ∏ i : Fin k,
    Y ((chunks k n x.1.1 i,chunks k n x.1.2 i),(chunks k n x.2.1 i,chunks k n x.2.2 i))
  have same (a b : Label (k*n)) : (∀ i, chunks k n a i = chunks k n b i) ↔ a = b :=
    ⟨fun h => (chunks k n).injective (funext h),fun h i => by rw [h]⟩
  simp only [Y,prod_boole,mem_univ,true_implies,forall_and,same]

def bucket (b : Fin k → ℕ) : Label (∑ i, b i) ≃ ((i : Fin k) → Label (b i)) :=
  Fintype.equivOfCardEq (by simp [Label,Fintype.card_pi,Finset.prod_pow_eq_pow_sum])

private def merge {u v : Fin k → ℕ} (T : (i : Fin k) → Table n (u i) (v i)) :
    Table (k*n) (∑ i, u i) (∑ i, v i) :=
  fun x p q => ∏ i, T i (chunks k n x i) (bucket u p i) (bucket v q i)

private lemma merge_bound {u v : Fin k → ℕ} (T : (i : Fin k) → Table n (u i) (v i))
    (bd : ∀ i x p q, |T i x p q| ≤ 2^0) : ∀ x p q, |merge T x p q| ≤ 2^0 := by
  intro x p q
  rw [merge,abs_prod,pow_zero]
  have h := prod_le_prod₀ (s:=univ) (fun i _ => abs_nonneg _) (fun i _ => bd i (chunks k n x i) (bucket u p i) (bucket v q i))
  simpa using h

lemma join (w : Fin k → I n → ℤ) (hw : ∀ i, IsRow (w i)) :
    IsRow (word w ∘ cutI k n) := by
  choose t b ht using hw
  let u (i) := (t i).u
  let v (i) := (t i).v
  have width : (∑ i, u i) + (∑ i, v i) ≤ k*n := by
    rw [←sum_add_distrib]
    simpa using sum_le_sum (s:=univ) fun i _ => (t i).width
  refine ⟨⟨_,_,width,merge (fun i => (t i).t₁),merge (fun i => (t i).t₂),
    merge (fun i => (t i).t₃),merge (fun i => (t i).t₄)⟩,
    ⟨merge_bound _ (fun i => (b i).1),merge_bound _ (fun i => (b i).2.1),
      merge_bound _ (fun i => (b i).2.2.1),merge_bound _ (fun i => (b i).2.2.2)⟩,?_⟩
  funext x
  simp only [Function.comp_apply,word,←ht,row,Term.contract,Fintype.prod_sum,prod_mul_distrib]
  refine Fintype.sum_equiv (bucket u) _ _ fun p => ?_
  refine Fintype.sum_equiv (bucket u) _ _ fun q => ?_
  refine Fintype.sum_equiv (bucket v) _ _ fun a => ?_
  refine Fintype.sum_equiv (bucket v) _ _ fun b => ?_
  rfl

end TensorBlocks.Side
