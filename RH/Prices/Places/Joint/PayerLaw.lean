-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Joint.PayerQueries

/-! At every selected prime, the same chosen integer table obeys
its two local inequalities and one total budget. A wire costs zero
in the total budget, forcing equality at every individual prime. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments

variable (j : RationalRead.Job) (x : Issue.Reading → ℝ)

noncomputable def H : RawCode → ℝ := fun c => x (Issue.global c) / (j.rate:ℝ)
def P (p : ↥j.primes) : RawCode → ℝ := x ∘ Issue.atPrime j p

theorem paid_at (c : RawCode) (m : ℕ)
    (h : (ExactPrice.budget j.rate Issue.global (Issue.atPrime j) j.order c m).holds 0 x) :
    0 ≤ recorded (H j x) (P j x) c m := by
  rw [ExactPrice.budget,ExactPrice.Test.le_ok,Lin.eval_zero,Lin.eval,Lin.eval_log,
    total_ok] at h
  simp only [RationalRead.Job.order,Lin.eval_minus,globalAt_eval,Lin.eval] at h
  rw [((Finset.sort_perm_toList _ _).map _).sum_eq,Finset.sum_map_toList] at h
  rw [zero_sub,neg_nonpos] at h
  exact h

structure Balanced (b : Issue.Panel) (r : Issue.Reading → ℝ) : Prop where
  target : 0 ≤ (∑ p, (P b.target r p b.target.cell - H b.target r b.target.cell)) +
    Real.log (l1Mass b.target.cell)
  bounds : ∀ p, let k := exponent b.target p * Real.log p.val.val
    k ≤ P b.target r p b.target.cell ∧ P b.target r p b.target.cell ≤ H b.target r b.target.cell + k
  wires : ∀ e ∈ b.wires, ∀ p, P b.target r p (wire e) = H b.target r (wire e)
  tests : ∀ t ∈ b.localRules, t.test.loss t.v.val.val (H b.target r) (P b.target r t.v) ≤ 0

theorem balanced (b : Issue.Panel) (h : (includeBounds b).test.holds 0 x) :
    Balanced b x := by
  simp only [Issue.Panel.test,includeBounds,ExactPrice.Test.holds,
     ExactPrice.Test.all_ok,ExactPrice.prime_ok] at h
  have mem (p : ↥b.target.primes) : p ∈ b.target.order := by simp [RationalRead.Job.order]
  refine ⟨paid_at b.target x _ _ h.1,?_,?_,fun t ht =>
    h.2.2 t (List.mem_append.mpr (.inl ht))⟩
  · intro p
    have a := h.2.2 (cap b.target p) (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨p,mem p,List.mem_cons_self ..⟩)))
    exact ⟨sub_nonpos.mp (max_le_iff.mp a).1,sub_nonpos.mp (max_le_iff.mp a).2⟩
  intro e he p
  have lo := paid_at b.target x (wire e) 1 (h.2.1 e he)
  rw [recorded,Nat.cast_one,Real.log_one,add_zero] at lo
  have hi (v : ↥b.target.primes) :
      P b.target x v (wire e) - H b.target x (wire e) ≤ 0 := by
    have y := h.2.2 (wireCap b.target v e) (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨v,mem v,List.mem_cons.mpr (.inr (List.mem_map_of_mem he))⟩)))
    have a := (max_le_iff.mp y).2
    change P b.target x v (wire e) - (H b.target x (wire e) +
      digits v.val.val ((wire e).coeff (start e)) * Real.log v.val.val) ≤ 0 at a
    simpa only [wire_digit,Int.cast_zero,zero_mul,add_zero] using a
  have zero := le_antisymm (Finset.sum_nonpos fun i _ => hi i) lo
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => hi i).mp zero p
    (Finset.mem_univ _))

end ExactPrice.Payments
end
