module
public import RH.Bounds.Choices.PeakReport
public import RH.Bounds.Choices.Convene

/-! A high row and all per-prime payments use a single table.
Neither endpoint estimate is an input to a numerical comparison. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

namespace Peak

open CommonRow

variable (P : Plan) (jobs : ℕ → Demand)

def barred (k B N : ℕ) : Bool :=
  !(P.rows k B).isEmpty && exclude (leftFail P.left (P.rows k B)) (prefixAt N)

def certify (k B N : ℕ) (jobs : ℕ → Demand) : Bool :=
  barred P k B N && (jobs k).trial B N

def paid (k B N : ℕ) (l : List Amount) : Bool :=
  (jobs k).tally B (Claim.entry (prefixAt N) l)

/-- A single finite check with no call to a search procedure. -/
def inspect (k B N : ℕ) : Option (List Amount × Verdict × Bool) := do
  let (l,v) ← report P k B N
  return (l,v,paid jobs k B N l)

theorem inspect_iff (k B N : ℕ) (l : List Amount) (v : Verdict) (b : Bool) :
    inspect P jobs k B N = some (l,v,b) ↔ report P k B N = some (l,v) ∧
      paid jobs k B N l = b := by
  cases h : report P k B N with
  | none => simp [inspect,h]
  | some a =>
    obtain ⟨t,r⟩ := a
    rw [inspect,h]
    change some (t,r,paid jobs k B N t) = some (l,v,b) ↔ _
    simp only [Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun ⟨e,d,m⟩ => ⟨⟨e,d⟩,e ▸ m⟩,fun ⟨⟨e,d⟩,m⟩ => ⟨e,d,e.symm ▸ m⟩⟩

end Peak
end ExactPrice.Temperatures
end
