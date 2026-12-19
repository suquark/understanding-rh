module
public import RH.Bounds.Choices.CounterRow
public import RH.Bounds.Choices.RoofPersist

/-! The search accepts the first successful pair at each k from start
onwards. The upper estimate rules out all pairs at sufficiently large k. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures.Peak
open RationalOnly Issue Residue CommonRow

variable (P : Plan) (jobs : ℕ → Demand) (start : ℕ)

def Stable := ∀ k, start ≤ k → Fixed P jobs k

def propose (h : Stable P jobs start) : ℕ → ℕ × ℕ := fun k =>
  if e : start ≤ k then (selectPair P jobs k 0 (h k e)).unpair else (0,0)

theorem contradict (h : Stable P jobs start) (u : Excludes P) : False := by
  obtain ⟨k,hk,refute⟩ := ((eventually_ge_atTop start).and u).exists
  let a := propose P jobs start h k
  have hit := (selected_pair P jobs k 0 (h k hk)).2.1
  rw [certify,Bool.and_eq_true,barred,Bool.and_eq_true] at hit
  apply refute a.1 a.2
  simpa only [a,propose,dite_eq_left hk] using hit.1.2

end ExactPrice.Temperatures.Peak
end
