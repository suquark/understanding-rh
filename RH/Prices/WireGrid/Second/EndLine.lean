module
public import RH.Tensor.Comparison.ProofTree
public import RH.Tensor.Wires.Restriction

/-! Join consecutive bits by local restrictions and attach the two
outside ends. The sites need not be distinct. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second
variable {K I T E : Type} [Field K] {m n h : ℕ}

lemma parallel {A B : Type*} [CommMonoid A] [CommMonoid B]
    (R : A → B → Prop) (one : R 1 1)
    (mul : ∀ {a b c d}, R a b → R c d → R (a*c) (b*d))
    [Fintype E] {f : E → A} {g : E → B} (each : ∀ e, R (f e) (g e)) :
    R (∏ e, f e) (∏ e, g e) := by
  suffices ∀ s : Finset E, R (∏ e ∈ s, f e) (∏ e ∈ s, g e) from this univ
  intro s
  induction s using Finset.induction with
  | empty => simpa only [prod_empty] using one
  | @insert e s he ih =>
    rw [prod_insert he, prod_insert he]
    exact mul (each e) ih

abbrev bit (K : Type) [Field K] (x y : T) := (Raw.edge K x y (Fin 2)).obj

lemma chain (x y : Fin (m+1) → T)
    (meet : ∀ k : Fin m, y k.castSucc = x k.succ) :
    (∏ i, bit K (x i) (y i)).Res (bit K (x 0) (y (Fin.last m))) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_one]
    exact Obj.Res.refl _
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    have tail := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun k => meet k.succ)
    have t : x (Fin.succ 0) = y 0 := (meet 0).symm
    simp only [Function.comp_apply, t, Fin.succ_last] at tail
    exact ((Obj.Res.refl _).mul tail).trans (TensorRate.wiring.join _ _ _ _)

lemma connect (x y : Fin (m+1) → T) (a b : T)
    (meet : ∀ k : Fin m, y k.castSucc = x k.succ) :
    ((bit K (x 0) a * bit K (y (Fin.last m)) b) * ∏ i, bit K (x i) (y i)).Res
      (bit K a b) := by
  rw [mul_right_comm, show bit K (x 0) a = bit K a (x 0) from Raw.edge_symm K _ _]
  have left := ((Obj.Res.refl (bit K a (x 0))).mul (chain x y meet)).trans
    (TensorRate.wiring.join _ _ _ _)
  exact (left.mul (.refl _)).trans (TensorRate.wiring.join _ _ _ _)

end FiniteStock.Shifts.Second
end
