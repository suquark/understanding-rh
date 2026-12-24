module
public import RH.Digits.Residues.Access.DemandBasis
public import RH.Coefficients.Bose.Face
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {I : Type}

abbrev Exp (I : Type) := I →₀ ℕ
abbrev Poly (I : Type) := MvPolynomial I (ZMod 2)

/-- Every input column of P is at the specified site and has bounded deduction. -/
def Pay (S : I → Prop) (a : I → ℝ) (c : ℝ) (P : MvPolynomial I (ZMod 2)) : Prop :=
  ∀ m, AddMonoidAlgebra.coeff P m ≠ 0 → m.filter S = m ∧ Finsupp.weight a m ≤ c

namespace Pay
variable {S : I → Prop} {a : I → ℝ} {c d : ℝ} {P Q : MvPolynomial I (ZMod 2)}

theorem const (S : I → Prop) (a : I → ℝ) (b : ZMod 2) : Pay S a 0 (C b) := by
  intro m hm
  rw [coeff_C] at hm
  split at hm
  · subst m; simp; ext; simp [Finsupp.filter_apply]
  · exact (hm rfl).elim

theorem var (S : I → Prop) (a : I → ℝ) (i : I) (h : S i) : Pay S a (a i) (X i) := by
  intro m hm
  rw [coeff_X] at hm
  split at hm
  · subst m; simp [h, Finsupp.weight_single]
  · exact (hm rfl).elim

theorem mono (h : Pay S a c P) (hle : c ≤ d) : Pay S a d P :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.trans hle⟩

theorem add (h : Pay S a c P) (g : Pay S a c Q) : Pay S a c (P+Q) := by
  intro m hm
  by_cases hp : MvPolynomial.coeff m P = 0
  · exact g m (by simpa [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp] using hm)
  exact h m hp

theorem mul (h : Pay S a c P) (g : Pay S a d Q) : Pay S a (c+d) (P*Q) := by
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨⟨r,s⟩,hrs,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hr,hcr⟩ := h r (left_ne_zero_of_mul hne)
  obtain ⟨hs,hcs⟩ := g s (right_ne_zero_of_mul hne)
  have heq : r+s=m := Finset.mem_antidiagonal.mp hrs
  rw [← heq,Finsupp.filter_add,hr,hs,map_add]
  exact ⟨rfl,add_le_add hcr hcs⟩

theorem pow (h : Pay S a c P) (j : ℕ) : Pay S a (j • c) (P^j) := by
  induction j with
  | zero => simpa using const S a 1
  | succ j ih => rw [succ_nsmul,pow_succ]; exact ih.mul h

theorem prod {ι : Type} {s : Finset ι} {q : ι → MvPolynomial I (ZMod 2)} {b : ι → ℝ}
    (h : ∀ i ∈ s, Pay S a (b i) (q i)) :
    Pay S a (∑ i ∈ s, b i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const S a 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))
end Pay

theorem face_prod {ι : Type} {s : Finset ι} {w : I → ℝ} {q r : ι → MvPolynomial I (ZMod 2)} {b : ι → ℝ}
    (h : ∀ i ∈ s, IsFace w (b i) (q i) (r i)) :
    IsFace w (∑ i ∈ s, b i) (∏ i ∈ s, q i) (∏ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsFace.one (K:=(ZMod 2)) w
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

end UniformDigits.BinomialRead.Columns
end
