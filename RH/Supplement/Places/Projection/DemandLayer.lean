module
public import RH.Prices.Places.Correction.WApply
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open Filter Real
open scoped Classical
variable {I Ω : Type*} {G : Filter Ω}

structure Ladder (G : Filter Ω) (I : Type*) where
  val : ℕ → Ω → I → ℝ
  cap : I → ℝ
  high (x : I) : ∀ᶠ u in G, val 0 u x ≤ cap x
  low (n : ℕ) (x : I) : ∀ᶠ u in G, 0 ≤ val n u x
  step (n : ℕ) (x : I) {δ : ℝ} : 0 < δ → ∀ᶠ u in G, val (n+1) u x ≤ val n u x + δ

namespace Ladder

variable (r : Ladder G I)
abbrev Request (I : Type*) := Finset I × ℕ

def fee (b : Request I) := 1 / ((b.2 : ℝ) + 1)
lemma pos (b : Request I) : 0 < fee b := by unfold fee; positivity

def ceiling (b : Request I) := ⌊(∑ x ∈ b.1, r.cap x) / fee b⌋₊ + 1

lemma more (b : Request I) : ∑ x ∈ b.1, r.cap x < r.ceiling b * fee b := by
  rw [← div_lt_iff₀ (pos b),ceiling,Nat.cast_succ]
  exact Nat.lt_floor_add_one _

def good (b : Request I) (u : Ω) (n : ℕ) : Prop :=
  n < r.ceiling b ∧ ∀ x ∈ b.1, |r.val n u x - r.val (n+1) u x| ≤ 2 * fee b

theorem meets (b : Request I) :
    ∀ᶠ u in G, ∃ n, r.good b u n := by
  let δ := fee b / ((b.1.card:ℝ)+1)
  have hd : 0 < δ := div_pos (pos b) (by positivity)
  have cost : δ*((b.1.card:ℝ)+1) = fee b := div_mul_cancel₀ _ (by positivity)
  rw [mul_add,mul_one,mul_comm] at cost
  filter_upwards [(eventually_all_finset b.1).mpr (fun x _ => r.high x),
    (eventually_all_finset b.1).mpr (fun x _ => r.low (r.ceiling b) x),
    (eventually_all_finset (Finset.range (r.ceiling b))).mpr
      (fun n _ => (eventually_all_finset b.1).mpr (fun x _ => r.step n x hd))]
    with u top base moves
  by_contra fail
  let g := fun n => ∑ x ∈ b.1, r.val n u x
  have drop (n : ℕ) (hn : n < r.ceiling b) : fee b ≤ g n - g (n+1) := by
    have miss : ¬ ∀ x ∈ b.1, |r.val n u x - r.val (n+1) u x| ≤ 2 * fee b :=
      fun h => fail ⟨n,hn,h⟩
    obtain ⟨x,hx⟩ := not_forall.mp miss
    obtain ⟨hx,a⟩ := not_forall.mp hx
    have nonneg (y) (hy : y ∈ b.1) : 0 ≤ (r.val n u y - r.val (n+1) u y) + δ := by
      linarith only [moves n (Finset.mem_range.mpr hn) y hy]
    have le := Finset.single_le_sum nonneg hx
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at le
    have bound : 0 ≤ (b.1.card:ℝ) * δ := by positivity
    apply le_of_not_gt
    intro small
    unfold g at small
    apply a
    rw [abs_le]
    constructor <;> linarith only [hd,bound,cost,nonneg x hx,le,small]
  have total (n : ℕ) (hn : n ≤ r.ceiling b) : g n + n * fee b ≤ g 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [ih (Nat.le_of_succ_le hn),drop n hn]
  have low : 0 ≤ g (r.ceiling b) := Finset.sum_nonneg base
  have high : g 0 ≤ ∑ x ∈ b.1, r.cap x := Finset.sum_le_sum top
  linarith only [low,high,r.more b,total (r.ceiling b) le_rfl]

end Ladder
end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
