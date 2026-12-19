module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin

/-! A coefficient of total degree d has powers 0,…,d of the cut parameter.
Exchanging the two inner lists reverses those powers. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open MvPolynomial Finset

namespace Crossing
abbrev ZP := Polynomial ℤ
abbrev Form (ι : Type) := MvPolynomial ι ZP
abbrev z {ι : Type} : Form ι := C Polynomial.X

def Reverse (d : ℕ) (p q : ZP) : Prop :=
  p.natDegree ≤ d ∧ Polynomial.reflect d p = q

variable {p q u v : ZP} {d e : ℕ}

lemma Reverse.zero : Reverse d 0 0 := by simp [Reverse]

lemma Reverse.add (a : Reverse d p q) (b : Reverse d u v) :
    Reverse d (p+u) (q+v) :=
  ⟨(Polynomial.natDegree_add_le ..).trans (max_le a.1 b.1),
    by rw [Polynomial.reflect_add,a.2,b.2]⟩

lemma Reverse.sub (a : Reverse d p q) (b : Reverse d u v) :
    Reverse d (p-u) (q-v) :=
  ⟨(Polynomial.natDegree_sub_le ..).trans (max_le a.1 b.1),
    by rw [Polynomial.reflect_sub,a.2,b.2]⟩

lemma Reverse.mul (a : Reverse d p q) (b : Reverse e u v) :
    Reverse (d+e) (p*u) (q*v) :=
  ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add a.1 b.1),
    by rw [Polynomial.reflect_mul _ _ a.1 b.1,a.2,b.2]⟩

variable {ι : Type} {f g h k : Form ι}

def Mirror (f g : Form ι) : Prop :=
  ∀ a : ι →₀ ℕ, Reverse a.degree (f.coeff a) (g.coeff a)

lemma Mirror.add (a : Mirror f g) (b : Mirror h k) : Mirror (f+h) (g+k) := by
  intro m
  simp only [AddMonoidAlgebra.coeff_add]
  exact (a m).add (b m)

lemma Mirror.sub (a : Mirror f g) (b : Mirror h k) : Mirror (f-h) (g-k) := by
  intro m
  rw [coeff_sub,coeff_sub]
  exact (a m).sub (b m)

lemma Mirror.mul (a : Mirror f g) (b : Mirror h k) : Mirror (f*h) (g*k) := by
  classical
  intro m
  rw [coeff_mul,coeff_mul]
  have per (x : (ι →₀ ℕ) × (ι →₀ ℕ)) (hx : x ∈ antidiagonal m) :
      Reverse m.degree (f.coeff x.1 * h.coeff x.2) (g.coeff x.1 * k.coeff x.2) := by
    rw [← mem_antidiagonal.mp hx, map_add]
    exact (a x.1).mul (b x.2)
  revert per
  induction antidiagonal m using Finset.induction_on with
  | empty => intro _; simpa using (Reverse.zero (d:=m.degree))
  | @insert i s hi ih =>
    intro per
    rw [sum_insert hi,sum_insert hi]
    exact (per i (mem_insert_self ..)).add (ih fun j hj => per j (mem_insert_of_mem hj))

lemma Mirror.one : Mirror (1 : Form ι) 1 := by
  classical
  intro m
  rw [coeff_one]
  split
  · subst m
    simp [Reverse,Polynomial.reflect_one]
  · exact Reverse.zero

lemma Mirror.prod {α : Type} (s : Finset α) {a b : α → Form ι} (h : ∀ i, Mirror (a i) (b i)) :
    Mirror (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Mirror.one (ι:=ι))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i).mul ih

lemma Mirror.linear (i : ι) : Mirror (X i) (z * X i) := by
  classical
  intro m
  rw [coeff_C_mul,coeff_X]
  split
  · subst m
    simp [Reverse,Polynomial.reflect_one]
  · simpa using (Reverse.zero (d:=m.degree))

lemma Mirror.linear' (i : ι) : Mirror (z * X i) (X i) := by
  classical
  intro m
  rw [coeff_C_mul,coeff_X]
  split
  · subst m
    simp [Reverse]
  · simpa using (Reverse.zero (d:=m.degree))

lemma Mirror.pair (i j : ι) : Mirror (z*(X i * X j)) (z*(X i * X j)) := by
  simpa only [mul_assoc,mul_left_comm] using (Mirror.linear' i).mul (Mirror.linear j)

end Crossing

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! Coefficients on two disjoint lists of variables. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open MvPolynomial Finset

namespace Crossing

variable {R ι κ : Type} [CommRing R]

lemma degree_join (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree := by
  rw [Finsupp.sumElim_eq_add,map_add,Finsupp.degree_mapDomain,Finsupp.degree_mapDomain]

private lemma joined_eq {a u : ι →₀ ℕ} {b v : κ →₀ ℕ} :
    u.sumElim v = a.sumElim b ↔ u = a ∧ v = b := by
  change Finsupp.sumFinsuppEquivProdFinsupp.symm (u,v) =
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a,b) ↔ _
  rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]

lemma read_join (p : MvPolynomial (ι ⊕ κ) R) (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    p.coeff (a.sumElim b) = ((sumRingEquiv R ι κ p).coeff a).coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]
  | monomial m c =>
    obtain ⟨⟨u,v⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective m
    unfold sumRingEquiv MvPolynomial
    by_cases e : u = a <;> simp [monomial,Finsupp.single_apply,joined_eq,e,AddMonoidAlgebra.coeff_single]

lemma read_mul (p : MvPolynomial ι R) (q : MvPolynomial κ R) (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    (rename Sum.inl p * rename Sum.inr q).coeff (a.sumElim b) = p.coeff a * q.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => simp only [map_add,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hp']
  | monomial u c =>
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => simp only [map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hq,hq']
    | monomial v d =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, ← Finsupp.sumElim_eq_add,
        coeff_monomial,coeff_monomial,coeff_monomial]
      by_cases h : u = a <;> simp [joined_eq,h]

end Crossing

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! Pad the reflected polynomial so that k goes to P+M+1-k.
Both sums then have fixed endpoints, including when either cutoff is zero. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing
open Finset Polynomial

theorem eval_sides {d P M m : ℕ} (size : m + d = P + M + 1) {f g : ZP}
    (rev : Reverse d f g) :
    f.eval 1 = (∑ k : Fin (P+1), f.coeff k.val) +
      ∑ k : Fin (M+1), (X^m * g).coeff k.val := by
  have pad : Reverse m 1 (X^m) := by simp [Reverse,reflect_one]
  have r : Reverse (P+M+1) f (X^m * g) := by
    rw [← size]
    simpa only [one_mul] using pad.mul rev
  have deg : f.natDegree < P+1+(M+1) := by have := r.1; omega
  rw [eval_eq_sum_range' deg,Fin.sum_univ_eq_sum_range (fun i => f.coeff i),
    Fin.sum_univ_eq_sum_range (Polynomial.coeff (X^m * g))]
  simp only [one_pow,mul_one]
  rw [sum_range_add,← sum_range_reflect (Polynomial.coeff (X^m * g)) (M+1)]
  apply congrArg ((∑ i ∈ range (P+1), f.coeff i) + ·)
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [← r.2, coeff_reflect, revAt_le (by omega)]
  congr 1
  omega

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing
end
