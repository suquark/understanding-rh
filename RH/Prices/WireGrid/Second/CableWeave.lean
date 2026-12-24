module
public import RH.Prices.WireGrid.Second.EndLine
public import RH.Prices.WireGrid.Second.CableLines

/-! Each position on a line is reached by a permutation of its copies.
Rearrange the factors at that position, keeping both outside bits.
This reduces the entire comparison to the ordinary restriction on one line. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Finset
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second.Cable
variable {K T P : Type} [Field K] [Fintype P] {m : ℕ}

lemma shuffle {M : Type*} [CommMonoid M] (l r : P → M) (f : P → Fin (m+1) → M)
    (σ : Fin (m+1) → Equiv.Perm P) :
    (∏ p, (l p*r p) * ∏ k, f p k) =
      ∏ p, (l (σ 0 p)*r (σ (Fin.last m) p)) * ∏ k, f (σ k p) k := by
  simp only [prod_mul_distrib, Equiv.prod_comp]
  rw [prod_comm (f:=f),prod_comm (f:=fun p k => f (σ k p) k)]
  congr 1
  exact prod_congr rfl fun k _ => (Equiv.prod_comp (σ k) (fun p => f p k)).symm

lemma weave (x y : P → Fin (m+1) → T) (a b : T) (σ : Fin (m+1) → Equiv.Perm P)
    (meet : ∀ p (k : Fin m), y (σ k.castSucc p) k.castSucc = x (σ k.succ p) k.succ) :
    (∏ p, (bit K (x p 0) a * bit K (y p (Fin.last m)) b) *
      ∏ k, bit K (x p k) (y p k)).Res ((bit K a b)^Fintype.card P) := by
  rw [shuffle (fun p => bit K (x p 0) a) (fun p => bit K (y p (Fin.last m)) b)
    (fun p k => bit K (x p k) (y p k)) σ, ← card_univ, ← prod_const]
  exact parallel Obj.Res (Obj.Res.refl _) (fun u v => u.mul v) fun p =>
    connect (fun k => x (σ k p) k) (fun k => y (σ k p) k) a b (meet p)

end FiniteStock.Shifts.Second.Cable
end
