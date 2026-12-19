module
public import RH.Bounds.PrimePowers.Schedule.SectorWalk
public import RH.Bounds.Demand.FiniteMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Work directly on the finite sectors. With n steps to go, pay n times
the one-step fee and add a multiple of the squared displacement. This
single expression also covers boundary rows where a step is unavailable. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
variable {Ω : Type*} {α : Type*} {β : Type*} {γ : Type*} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}

open Activation.Gain Activation.Gain.Run
open scoped Classical
namespace Costs
variable {I : Type} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 620000 in
theorem walk {J : (I → ℕ) → Type*} (Y : ∀ b, J b → Ω → ℝ)
    {P g τ M U D r : ℝ} {R : Set (I → ℝ)}
    (hr : 0 < r) (sub : ∀ x : I → ℝ, ‖x‖ ≤ 2*r → x ∈ R) (hp : 0 < P)
    (hD : 0 ≤ D) (count : (Fintype.card I : ℝ) = M) (hm : 0 < M)
    (hg : 0 < g) (htau : 0 < τ) (hu : 0 ≤ U)
    {eps : ℝ} (heps : 0 < eps) {q : ℚ} (large : need P g τ M D r eps ≤ q) :
    let t := stride P M τ q
    (∀ b, age b = steps q → shift t g M b ∈ R → Costs G (Y b) B 0) →
    (∀ b, age b < steps q → shift t g M b ∈ R → Costs G (Y b) B D) →
    (∀ b, Base R t g M (steps q) b →
      Costs G (Y b) (mean M (fun p => Y (touch b p))) (t*(U+eps/2/P)/M)) →
    Costs G (Y 0) B ((P*U+eps)/τ) := by
  intro t tail cap step
  let W := U+eps/2/P
  let N := steps q
  let L := D/r^2
  let fee := W+t*L*(g^2*(M-1))
  let price (n : ℕ) (b : I → ℕ) := n*t*fee/M + L*energy t g M b
  have hL : 0 ≤ L := by unfold L; positivity
  have ht : 0 < t := stride_pos hp hm htau q
  have h1 : 1 ≤ M := by
    rw [←count] at hm ⊢
    exact_mod_cast Nat.succ_le_of_lt (show 0 < Fintype.card I by exact_mod_cast hm)
  have paid := step_budget (U:=U) hp hm hg htau hr heps large
  have hf : 0 ≤ fee := by unfold fee W; have := sub_nonneg.mpr h1; positivity
  have upper (n : ℕ) (b : I → ℕ) (length : N=age b+n) (ok : shift t g M b ∈ R) :
      Costs G (Y b) B (price n b) := by
    induction n generalizing b with
    | zero =>
      have last : age b = N := by omega
      have hsq : 0 ≤ energy t g M b := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (tail b last ok).mono (by unfold price; positivity)
    | succ n ih =>
      have early : age b < N := by omega
      rcases le_or_gt (r^2) (energy t g M b) with far | near
      · have large : D ≤ L*r^2 := (div_le_iff₀ (by positivity : 0 < r^2)).mp le_rfl
        exact (cap b early ok).mono ((large.trans (mul_le_mul_of_nonneg_left far hL)).trans
          (le_add_of_nonneg_left (by positivity)))
      have good := covered hr sub h1 ht hg paid.1 early ok near
      have kids (p : I) : Costs G (Y (touch b p)) B (price n (touch b p)) :=
        ih _ (by rw [next]; omega) (good.2.2.2 p)
      refine ((step b good).trans (mean_le count hm (Y:=fun p => Y (touch b p)) kids)).mono ?_
      simp only [price,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,count,←Finset.mul_sum,energy_sum count hm,Nat.cast_succ]
      apply le_of_eq
      unfold fee W
      field_simp
      ring
  have zero : shift t g M (0 : I → ℕ) = 0 := by ext; simp [shift,age_zero]
  have origin := sub (shift t g M (0 : I → ℕ)) (by rw [zero,norm_zero]; positivity)
  refine (upper N 0 (by simp [age_zero]) origin).mono ?_
  simp only [price,energy,zero,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,mul_zero,add_zero]
  exact paid.2

end Costs
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
