module
public import RH.Bounds.Stage.StageTests
import Mathlib.Tactic.Linarith

/-! A lower comparison needs a finite subset, chosen before the ground
reply. An upper comparison bounds every row. Enlarging the subset to a
full degree box preserves both facts. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (Z : Kit K)
variable {I : Type} (y : I → Unified.Row K → ℝ)

def tracks (i : I) (f : Line) :=
  ∀ᶠ x in plus Z, |f.eval (Claim.old w x) - y i x| ≤ slack.val

structure Listing (rows : ℕ → List Line) : Prop where
  inhabited : Nonempty I
  visits : ∀ i : I, ∀ᶠ B in atTop, ∃ f ∈ rows B, tracks w Z y i f
  only : ∀ B, ∀ f ∈ rows B, ∃ i : I, tracks w Z y i f

variable {w Z y} {rows : ℕ → List Line} (pool : Listing w Z y rows)
variable {a : Line} {A C : Unified.Row K → ℝ} {c d : ℝ}

open PriceDescent
theorem positive : 0 < slack.val := (Grid.rounding_spec 32).1

include pool
theorem lower_box
    (ha : ∀ x, |a.eval (Claim.old w x) - (A x - c)| ≤ slack.val)
    (h : Costs (plus Z) (fun (_ : Unit) => A) y c) :
    ∀ᶠ B in atTop, rows B ≠ [] ∧ ∀ᶠ x in plus Z, ∃ f ∈ rows B,
      a.eval (Claim.old w x) < f.eval (Claim.old w x) + 4 * slack.val := by
  classical
  obtain ⟨i₀⟩ := pool.inhabited
  obtain ⟨t,ht⟩ := h () slack.val positive
  filter_upwards [pool.visits i₀,(eventually_all_finset t).mpr (fun i _ => pool.visits i)]
    with B occupied ready
  obtain ⟨f,hf,_⟩ := occupied
  refine ⟨List.ne_nil_of_mem hf,?_⟩
  have near : ∀ᶠ x in plus Z, ∀ i ∈ t, ∃ v ∈ rows B,
      |v.eval (Claim.old w x) - y i x| ≤ slack.val := by
    refine (eventually_all_finset t).mpr ?_
    intro i hi
    obtain ⟨v,hv,e⟩ := ready i hi
    filter_upwards [e] with x h
    exact ⟨v,hv,h⟩
  filter_upwards [ht,near] with x h yes
  obtain ⟨i,hi,m⟩ := h
  obtain ⟨v,hv,e⟩ := yes i hi
  exact ⟨v,hv,by linarith only [m,(abs_le.mp e).1,(abs_le.mp (ha x)).2,positive]⟩

theorem upper_box
    (h : Costs (plus Z) y (fun (_ : Unit) => C) d) (B : ℕ) :
    ∀ᶠ x in plus Z, ∀ f ∈ rows B,
      f.eval (Claim.old w x) ≤ C x + d + 2 * slack.val := by
  refine (eventually_all_finite (rows B).finite_toSet).mpr ?_
  intro f hf
  obtain ⟨i,e⟩ := pool.only B f hf
  obtain ⟨_,ht⟩ := h i slack.val positive
  filter_upwards [ht,e] with x h near
  obtain ⟨_,_,m⟩ := h
  linarith only [m,(abs_le.mp near).2]

end ExactPrice.Temperatures
end
