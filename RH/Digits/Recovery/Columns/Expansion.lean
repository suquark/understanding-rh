module
public import RH.Digits.Recovery.Columns.Kernel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {L I : Type} [Fintype I]
    (V : View Plane L) (row : I → Pair) (p : I → Plane) (a : I → ℝ)
    (z : I → L → ZMod 2) (S : I → Prop)

theorem limited (t : ℝ) (l : L) (e : Deg I I) (P : Poly I) :
    Function.support (fun d => ((table V row p a z).graded t).coeff l d * kernel S P d e) ⊆
      ↑(P.support.image (put S e)) := by
  intro d h
  obtain ⟨hd,hm⟩ := kernel_ne S (right_ne_zero_of_mul h)
  exact Finset.mem_image.mpr ⟨_,hm,hd⟩

private theorem expand (l : L) (P : Poly I) :
    bind₁ (valueAt z l) P = ∑ m ∈ P.support,
      C (AddMonoidAlgebra.coeff P m) * (table V row p a z).powers m l := by
  conv_lhs => rw [P.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [bind₁_monomial, applied]
  congr 1
  exact Finsupp.prod_fintype m (fun i k => valueAt z l i ^ k) (by simp)

theorem convolution (t : ℝ) (l : L) (e : Deg I I) (P : Poly I)
    (h : ∀ m ∈ P.support, m.filter S = m) :
    (∑ᶠ d, ((table V row p a z).graded t).coeff l d * kernel S P d e) =
      AddMonoidAlgebra.coeff (bind₁ (valueAt z l) P *
        (table V row p a z).powers (outside S e.2) l) e.1 := by
  rw [finsum_eq_sum_of_support_subset _ (limited V row p a z S t l e P),
    Finset.sum_image (put_inj S e).injOn,expand V row p a z, Finset.sum_mul,coeff_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Bose.graded_coeff, kernel_put S P (h m hm)]
  dsimp only [put]
  rw [Bose.powers_add, Pi.mul_apply, mul_assoc, coeff_C_mul, mul_comm]

theorem price (t : ℝ) (ht : 0 < t) (W : View Plane L) (c : I → ℝ) (y : I → L → ZMod 2)
    (hc : ∀ i, ¬ S i → c i = a i)
    (d e : Deg I I) (P : Poly I) (E : ℝ)
    (hp : Pay S a (Finsupp.weight c (e.2.filter S) + E) P)
    (h : kernel S P d e ≠ 0) :
    ((table W row p c y).graded t).score e ≤
      ((table V row p a z).graded t).score d + E/t := by
  obtain ⟨hd,hm⟩ := kernel_ne S h
  have he := (hp _ (mem_support_iff.mp hm)).2
  have hrow : e.1 = d.1 := (Prod.mk.inj hd).1
  have ho : Finsupp.weight c (outside S e.2) = Finsupp.weight a (outside S e.2) := by
    rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : ¬ S i := by
      intro hm
      exact (Finsupp.mem_support_iff.mp hi) (by simp [outside,hm])
    rw [hc i hn]
  have ha : Finsupp.weight a d.2 = Finsupp.weight a (d.2.filter S) +
      Finsupp.weight a (outside S e.2) := by rw [←map_add,(Prod.mk.inj hd).2]
  have hx : Finsupp.weight c e.2 = Finsupp.weight c (e.2.filter S) +
      Finsupp.weight a (outside S e.2) := by rw [← ho,←map_add,split]
  rw [charge,charge, ←add_div,div_le_div_iff_of_pos_right ht,hrow,ha,hx]
  linarith only [he]

end UniformDigits.BinomialRead.Columns
end
