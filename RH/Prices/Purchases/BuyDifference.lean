module
public import RH.Prices.Purchases.BuyOffer
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
namespace ShortFit.Batch
variable {K X : Type} [Field K]

/-- Pair the coefficient of order j in (v - u + z u) raised to the
tensor power n with a j. Only a 0 through a n occur. -/
def combine (v u : X → K) (a : ℕ → K) (n : ℕ) (x : Fin n → X) :=
  ∑ f : Fin n → Bool, a (countOnes f).val * ∏ i, (if f i then u else v-u) (x i)

theorem combine_pick (v u : X → K) {n : ℕ} (r : Fin (n+1)) :
    combine v u (fun i => if i = r.val then 1 else 0) n =
    binaryPart (fun i => if i then u else v-u) r := by
  funext x
  unfold combine
  rw [← Fintype.sum_fiberwise countOnes,Finset.sum_eq_single r]
  · simp only [binaryPart, Finset.sum_apply,tpi_apply]
    exact Finset.sum_congr rfl fun f _ => by rw [f.property,ite_eq_left rfl,one_mul]
  · intro s _ ne
    apply Finset.sum_eq_zero
    intro f _
    simp only [f.property, show s.val ≠ r.val from fun e => ne (Fin.ext e), ↓reduceIte, zero_mul]
  · simp

private lemma weight {n : ℕ} (b : Bool) (f : Fin n → Bool) :
    (countOnes ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)) (b,f))).val =
      (if b then 1 else 0) + (countOnes f).val := by
  have count {m : ℕ} (w : Fin m → Bool) : (countOnes w).val = ∑ i, if w i then 1 else 0 := by
    simpa using (sum_bool_word (fun x => if x then (1:ℕ) else 0) w).symm
  rw [count,count f,Fin.sum_univ_succ]
  simp [Fin.consEquiv]

def delta (a : ℕ → K) (i : ℕ) := a (i+1) - a i

theorem combine_succ (v u : X → K) (a : ℕ → K) (n : ℕ) (x : Fin (n+1) → X) :
    combine v u a (n+1) x =
      v (x 0) * combine v u a n (fun i => x i.succ) +
      u (x 0) * combine v u (delta a) n (fun i => x i.succ) := by
  unfold combine
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [weight,weight,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,
    ↓reduceIte,Bool.false_eq_true,Nat.add_comm 1,zero_add,Pi.sub_apply,delta]
  ring

end ShortFit.Batch
end
