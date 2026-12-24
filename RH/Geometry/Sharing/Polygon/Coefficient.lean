module
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace PlanarPrice

variable {K : Type} [Field K] {L b : ℕ}

/-- A single common letter suffices to enforce a bounded integer sum.
The nonzero multiplier is the same on all retained entries. -/
theorem selector (K : Type) [Field K] (hb : b < L) :
    ∃ c : Fin L → K[X], ∃ p : K[X], p ≠ 0 ∧
      ∀ d : ℕ, d < L → (∑ i : Fin L, c i * X ^ (i.val*d)) =
        if d = b then p else 0 := by
  let J := (Finset.range L).erase b
  let h : Polynomial K[X] := ∏ j ∈ J, (X - C (X ^ j))
  have size : h.natDegree < L := by
    have v : J.card < L := by
      rw [show J=(Finset.range L).erase b from rfl,Finset.card_erase_of_mem
        (Finset.mem_range.mpr hb),Finset.card_range]
      omega
    refine lt_of_le_of_lt ((natDegree_prod_le J (fun j => (X - C (X ^ j : K[X])))).trans ?_) v
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, le_refl]
  let p := ∏ j ∈ J, ((X ^ b : K[X]) - X ^ j)
  refine ⟨fun i => h.coeff i, p, Finset.prod_ne_zero_iff.mpr ?_,?_⟩
  · intro i hi
    apply sub_ne_zero.mpr
    intro e
    have ne := (Finset.mem_erase.mp hi).1
    have g := congrArg natDegree e
    simp only [natDegree_X_pow] at g
    exact ne g.symm
  intro d hd
  have l := eval_eq_sum_range' size (X ^ d : K[X])
  rw [←Fin.sum_univ_eq_sum_range] at l
  simp only [←pow_mul,mul_comm d] at l
  rw [←l,show h=∏ j ∈ J,(X - C (X ^ j)) from rfl,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  split
  · next e => subst d; rfl
  next ne =>
    exact Finset.prod_eq_zero (show d ∈ J from Finset.mem_erase.mpr ⟨ne,Finset.mem_range.mpr hd⟩) (sub_self _)


/-- Uniform weight selection. The size of the common alphabet depends
only on the first equation. The second score need be maximal only on it. -/
theorem keep_top (K : Type) [Field K] (hb : b < L) (m : ℕ) :
    ∃ c : Fin L → K[X], ∃ D : ℕ, ∀ a e : ℕ, a < L → (a=b → e ≤ m) →
    let f : K[X] := ∑ i, c i * X ^ ((i : Fin L).val*a+e)
    f.natDegree ≤ D ∧ f.coeff D = if a=b ∧ e=m then 1 else 0 := by
  obtain ⟨c,p,hp,sel⟩ := selector K hb
  let u : K := p.leadingCoeff⁻¹
  refine ⟨fun i => C u * c i, p.natDegree+m, fun a e ha he => ?_⟩
  have z : (∑ i, C u * c i * X ^ ((i : Fin L).val*a+e)) =
      C u * ((if a=b then p else 0) * X ^ e) := by
    rw [←sel a ha, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
  dsimp only
  rw [z]
  by_cases t : a=b
  · have le := he t
    have ub : (C u * (p*X^e)).natDegree ≤ p.natDegree+e := by
      simpa using (natDegree_mul_le (p:=C u) (q:=p*X^e)).trans
        (Nat.add_le_add_left (natDegree_mul_le (p:=p) (q:=X^e)) _)
    rw [ite_eq_left t]
    refine ⟨ub.trans (Nat.add_le_add_left le _),?_⟩
    rcases le.eq_or_lt with h|h
    · subst e
      rw [ite_eq_left ⟨t,rfl⟩, coeff_C_mul, coeff_mul_X_pow, coeff_natDegree]
      exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)
    rw [ite_eq_right (fun h' => h.ne h'.2)]
    exact coeff_eq_zero_of_natDegree_lt (ub.trans_lt (Nat.add_lt_add_left h _))
  simp [t]

variable {E I J : Type} [Fintype I] [Fintype J] {d : ℕ}

/-- Each local test in N copies only needs the total exponent at that site. -/
def total (w : I → J → E → ℕ) {n : ℕ} (k : Fin n → J) (x : Fin n → E) (i : I) :=
  ∑ j, w i (k j) (x j)

def polynomial (c : J → K[X]) (w : I → J → E → ℕ) (x : E) : K[X] :=
  ∑ k, c k * X ^ (∑ i, w i k x)

def block (c : J → K[X]) {n : ℕ} (d : ℕ) (k : Fin n → J) (t : I → ℕ) : K :=
  ((∏ j, c (k j)) * X ^ (∑ i, t i)).coeff (n*d)

theorem recover {c : J → K[X]} {w : I → J → E → ℕ} {u : E → K}
    (deg : ∀ x, (polynomial c w x).natDegree ≤ d)
    (coeff : ∀ x, (polynomial c w x).coeff d = u x)
    {n : ℕ} (x : Fin n → E) :
    (∏ j, u (x j)) = ∑ k, block c d k (total w k x) := by
  have eq := coeff_prod_of_natDegree_le Finset.univ (fun j => polynomial c w (x j)) d
    (fun j _ => deg _)
  simp only [Finset.card_univ, Fintype.card_fin,coeff] at eq
  rw [←eq]
  simp only [polynomial,Fintype.prod_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_comm]
  rfl

end PlanarPrice
end
