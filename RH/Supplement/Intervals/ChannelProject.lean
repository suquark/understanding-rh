module
public import RH.Supplement.Intervals.ChannelMark
import Mathlib.Algebra.BigOperators.Fin

/-! The k by k diagonal tensor is a principal submatrix of the
l by l tensor whenever k ≤ l. Both projections have entries 0 or 1. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.Channel
open Certified.RationalRead.LocalBound.FiniteDemand

abbrev word (e : Line) (k : ℕ) : RawCode :=
  let x := RawLabel.label (sides e) k
  ⟨k^2,2,sides e,x.color,x.coeff,x.ok⟩

variable (e : Line) {k l : ℕ}

theorem one_at (hk : 0 < k) : ∃ j, (word e k).coeff j ≠ 0 := by
  let a : Fin 2 → Fin k := fun _ => ⟨0,hk⟩
  exact ⟨finFunctionFinEquiv a,by simp [RawLabel.label,RawLabel.assignment,a]⟩

theorem witnessed {X : Type} [Fintype X] {x : X → ℚ} (h : ∃ i, x i ≠ 0) : live x = true :=
  decide_eq_true h

theorem active (hk : 0 < k) : live (word e k).coeff = true :=
  witnessed (one_at e hk)

def incl (h : k ≤ l) (j : Fin (k^2)) : Fin (l^2) :=
  finFunctionFinEquiv (fun i => (RawLabel.assignment j i).castLE h)

def principal (h : k ≤ l) : RationalRead.Kernel Watch.Grid (Fin (word e l).n)
    (Fin (word e k).n) :=
  ⟨2,sides e,fun i v => if RawLabel.assignment v.1 i =
    (RawLabel.assignment v.2 i).castLE h then 1 else 0,1⟩

theorem extracts (h : k ≤ l) (i : Fin (l^2)) (j : Fin (k^2)) :
    (principal e h).entry (i,j) = if i = incl h j then 1 else 0 := by
  have eq : i = incl h j ↔ ∀ r : Fin 2, RawLabel.assignment i r =
      (RawLabel.assignment j r).castLE h := by
    rw [← (@finFunctionFinEquiv l 2).symm.injective.eq_iff]
    simp only [incl,Equiv.symm_apply_apply,funext_iff]
    rfl
  simp only [eq]
  change 1*(∏ r : Fin 2, if RawLabel.assignment i r =
    (RawLabel.assignment j r).castLE h then (1:ℚ) else 0) = _
  simp only [one_mul,Fin.prod_univ_two,Fin.forall_fin_two]
  split_ifs <;> simp_all

theorem projected (h : k ≤ l) (j : Fin (k^2)) :
    (word e k).coeff j = ∑ i, (word e l).coeff i * (principal e h).entry (i,j) := by
  rw [Finset.sum_eq_single (incl h j)]
  · rw [extracts,ite_eq_left rfl,mul_one]
    simp [RawLabel.label,incl,RawLabel.assignment]
  · intro i _ ne
    rw [extracts,ite_eq_right ne,mul_zero]
  · intro no
    exact (no (Finset.mem_univ _)).elim

theorem respects (h : k ≤ l) :
    (principal e h).localOK (rel (word e l)) (rel (word e k)) = true := by
  apply decide_eq_true
  intro r i j left right
  have eq₁ : RawLabel.assignment i.1 r = RawLabel.assignment j.1 r :=
    Fin.ext (of_decide_eq_true left r rfl)
  have eq₂ : RawLabel.assignment i.2 r = RawLabel.assignment j.2 r :=
    Fin.ext (of_decide_eq_true right r rfl)
  simp only [principal,eq₁,eq₂]

theorem paid (h : k ≤ l) (hk : 0 < k) (p : ℕ) :
    (PrimeRule.kernel (word e l) (word e k) (principal e h)).check p = true := by
  simp only [PrimeRule.check,Kernel.test,Kernel.check,Kernel.safe,
    active e hk,active e (hk.trans_le h),Bool.and_eq_true,decide_eq_true_eq,true_and]
  refine ⟨⟨respects e h,projected e h⟩,?_⟩
  rintro ⟨i,j⟩
  rw [extracts]
  split <;> simp [RationalRead.small,digits]

end ExactPrice.Payments.Channel
end
