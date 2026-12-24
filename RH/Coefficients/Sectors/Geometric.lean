module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Word
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum

/-! Group finite prefixes by the number of marks before the final divider. -/
public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

variable {n : ℕ}

theorem card (n d : ℕ) :
    Nat.card (Word n d) = (n + d - 1).choose d := by
  let s := (Finset.univ : Finset (Fin n))
  let e : Word n d ≃ (s.finsuppAntidiag d) :=
    { toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, by
        simp [Finset.mem_finsuppAntidiag, s]⟩
      invFun f := ⟨f.val, (Finset.mem_finsuppAntidiag.mp f.property).1⟩
      left_inv _ := ext fun i => by simp
      right_inv _ := Subtype.ext (Finsupp.ext fun i => by simp) }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]

theorem card_pos (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Word n d) := by
  rw [card]
  exact Nat.choose_pos (by omega)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

/-- Weight of all prefixes with n dividers and k marks, before the next symbol. -/
def node (z : ℝ) (n k : ℕ) : ℝ := ((n+k).choose k : ℝ) * z^k * (1-z)^n

theorem step (z : ℝ) (n k : ℕ) :
    node z (n+1) (k+1) = z * node z (n+1) k + (1-z) * node z n (k+1) := by
  unfold node
  rw [← add_assoc (n+1) k, ← add_assoc n k, Nat.choose_succ_succ' (n+1+k) k,
    show n+1+k=n+k+1 by omega, Nat.cast_add, pow_succ, pow_succ]
  ring

/-- The decrease in mass completed by the (n+2)nd divider is the mass
of prefixes ending instead at the (K+1)st mark with n+1 dividers. -/
theorem flow (z : ℝ) (n K : ℕ) :
    (∑ k ∈ range (K+1), (1-z) * node z (n+1) k) + z * node z (n+1) K =
      ∑ k ∈ range (K+1), (1-z) * node z n k := by
  induction K with
  | zero => simp [node,pow_succ]; ring
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ (fun k => (1-z) * node z n k)]
    linarith only [ih,step z n K]

/-- For the cutoff in the second bound, the last omitted group is the largest. -/
theorem stopped {z : ℝ} (hp : 0 < z) (hz : z < 1) (n K : ℕ) :
    let W := ∑ k ∈ range (K+1), (1-z) * node z n k
    W ≤ 1 ∧ ((n+1:ℝ)*z ≤ K*(1-z) → 1 ≤ W + (n+1:ℝ)*z*node z n K) := by
  have hy : 0 < 1 - z := sub_pos.mpr hz
  dsimp only
  induction n with
  | zero =>
    have a : (∑ k ∈ range (K+1), (1-z)*node z 0 k) = 1-z^(K+1) := by
      simp [node,← mul_sum]
      rw [mul_comm,geom_sum_mul_neg]
    rw [a]
    refine ⟨sub_le_self _ (by positivity),fun _ => ?_⟩
    simp [node,pow_succ,mul_comm]
  | succ n ih =>
    have pos : 0 ≤ node z n K := by unfold node; positivity
    have pos' : 0 ≤ node z (n+1) K := by unfold node; positivity
    have eq := flow z n K
    refine ⟨by linarith only [eq,ih.1,mul_nonneg hp.le pos'],fun h => ?_⟩
    push_cast at h ⊢
    have hold := ih.2 (by linarith only [hp,h])
    have hratio : ((n:ℝ)+1)*node z (n+1) K =
        ((n:ℝ)+K+1)*(1-z)*node z n K := by
      have c := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_mul_succ_eq (n+K) K)
      rw [show n+K+1-K=n+1 by omega] at c
      push_cast at c
      unfold node
      rw [show n+1+K=n+K+1 by omega]
      linear_combination -(z^K*(1-z)^(n+1))*c
    have up : node z n K ≤ node z (n+1) K := by
      apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<n+1)).mp
      rw [hratio]
      exact mul_le_mul_of_nonneg_right (by linarith only [h,hp]) pos
    linarith only [hold,eq,mul_le_mul_of_nonneg_left up
      (show 0 ≤ ((n:ℝ)+1)*z by positivity)]

/-- Stop at the Nth divider. Only the degree k of the preceding marks varies. -/
def mass (z : ℝ) (N k : ℕ) := (Nat.card (Word N k) : ℝ) * z^k * (1-z)^N

theorem mass_eq (z : ℝ) (n k : ℕ) :
    mass z (n+1) k = (1-z) * node z n k := by
  rw [mass,Word.card,show n+1+k-1=n+k by omega,pow_succ,node]
  ring

theorem individual {N : ℕ} (hn : 0 < N) (k : ℕ) {z : ℝ} (hp : 0 < z) (hz : z < 1) :
    mass z N k ≤ 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [mass_eq]
  have hy : 0 < 1-z := sub_pos.mpr hz
  exact le_trans (single_le_sum (f:=fun j => (1-z)*node z n j)
    (fun i _ => by unfold node; positivity) (mem_range.mpr (Nat.lt_succ_self k)))
    (stopped hp hz n k).1

theorem sandwich {N K : ℕ} (hn : 0 < N) {z : ℝ} (hp : 0 < z) (hz : z < 1)
    (cut : (N:ℝ)*z ≤ K*(1-z)) :
    ∃ k ∈ range (K+1), 1 ≤ (2*(K:ℝ)+1)*mass z N k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ] at cut
  have hk := mem_range.mpr (Nat.lt_succ_self K)
  obtain ⟨k,hk',h⟩ := exists_max_image (range (K+1)) (mass z (n+1)) ⟨_,hk⟩
  refine ⟨k,hk',?_⟩
  have main := sum_le_card_nsmul _ _ _ h
  rw [card_range,nsmul_eq_mul,Nat.cast_succ] at main
  have tail := mul_le_mul_of_nonneg_left (h _ hk) (Nat.cast_nonneg (α:=ℝ) K)
  simp_rw [mass_eq] at main tail ⊢
  have hy : 0 < 1-z := sub_pos.mpr hz
  have cmp := mul_le_mul_of_nonneg_right cut (show 0 ≤ node z n K by unfold node; positivity)
  linarith only [main,tail,cmp,(stopped hp hz n K).2 cut]

end OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
end
