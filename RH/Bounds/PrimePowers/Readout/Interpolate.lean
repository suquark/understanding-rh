module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation with one common index

The algebraic part of the catalyst interpolation step in Chapter 11
of the ERH manuscript. The site receiving the values `zᵢ+c wᵢ` and
the shared index `c` emits (after summing over `c`) the tuple of labels
encoding `wᵢ`, via a local linear map with the matrix entries below.

Equivalently to interpolating the top coefficient, we extrapolate at
0 from the nodes `c⁻¹` (after combining the two Vandermonde maps).
-/

open Finset Polynomial

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- Evaluate one cardinal polynomial directly by field operations. -/
public def cardinalValue {F A : Type*} [Field F] [Fintype A] [DecidableEq A]
    (f : A → F) (b : A) (x : F) : F :=
  ∏ j ∈ univ.erase b, (f b - f j)⁻¹ * (x - f j)

private lemma cardinalValue_eval {F A : Type*} [Field F] [Fintype A] [DecidableEq A]
    (f : A → F) (b : A) (x : F) :
    cardinalValue f b x = (Lagrange.basis univ f b).eval x := by
  simp only [cardinalValue,Lagrange.basis,Lagrange.basisDivisor,eval_prod,
    eval_mul,eval_C,eval_sub,eval_X]

/-- The scalar index d is shared across all output coordinates. -/
public def decodeGrid {F I A D : Type*} [Field F] [Fintype I] [Fintype A] [Fintype D]
    [DecidableEq A] [DecidableEq D] (f : A → F) (s : D → F) (d : D)
    (y : I → F) (b : I → A) : F :=
  (∏ i, cardinalValue f (b i) ((s d)⁻¹ * y i)) *
    cardinalValue (fun e => (s e)⁻¹) d 0

public theorem decodeGrid_eq {F I A D : Type*} [Field F] [Fintype I] [Fintype A] [Fintype D]
    [DecidableEq A] [DecidableEq D] [DecidableEq (I → A)]
    {f : A → F} (hf : Function.Injective f)
    {s : D → F} (hs : Function.Injective s) (hs0 : ∀ d, s d ≠ 0)
    (hcard : Fintype.card I * (Fintype.card A - 1) < Fintype.card D)
    (a : I → A) (z : I → F) (b : I → A) :
    (∑ d, decodeGrid f s d (fun i => z i + s d * f (a i)) b) = if a = b then 1 else 0 := by
  let L := Lagrange.basis univ f
  let t (d : D) := (s d)⁻¹
  let weight (d : D) := (Lagrange.basis univ t d).eval 0
  let p := ∏ i, (L (b i)).comp (X * C (z i) + C (f (a i)))
  have hp : p.natDegree ≤ Fintype.card I * (Fintype.card A - 1) := by
    dsimp [p]
    refine (natDegree_prod_le _ _).trans ?_
    convert Finset.sum_le_sum (g := fun _ => Fintype.card A - 1) ?_ using 1
    · simp
    intro i _
    refine natDegree_comp_le.trans ?_
    conv_rhs => rw [← mul_one (Fintype.card A - 1)]
    apply Nat.mul_le_mul
    · unfold L
      rw [Lagrange.natDegree_basis hf.injOn (mem_univ _),card_univ]
    · compute_degree!
  have hd : p.degree < (#(univ : Finset D) : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [card_univ]
    exact_mod_cast hp.trans_lt hcard
  calc
    _ = ∑ d, p.eval (t d) * weight d := by
      simp only [decodeGrid,cardinalValue_eval,p,eval_prod,eval_comp,eval_add,eval_mul,eval_X,
        eval_C,mul_add,t,inv_mul_cancel_left₀ (hs0 _)]
      rfl
    _ = p.eval 0 := by
      have ht : Function.Injective t := inv_injective.comp hs
      conv_rhs => rw [Lagrange.eq_interpolate ht.injOn hd]
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp [weight]
    _ = _ := by
      have h (x y : A) : (L y).eval (f x) = if x = y then 1 else 0 := by
        split_ifs with h
        · subst y
          exact Lagrange.eval_basis_self hf.injOn (mem_univ _)
        · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)
      simp [p, eval_prod, eval_comp, h, prod_ite_zero, ← funext_iff]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
