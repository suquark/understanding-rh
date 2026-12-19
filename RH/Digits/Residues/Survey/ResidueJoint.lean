module
public import RH.Digits.Residues.Survey.ResidueSweep

/-! A finite list of comparisons can be made with one answer at the base
and one value for each residue. Decide which lifts compete before choosing
a winner. Different comparisons may have different winning candidates. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Residue
open RationalOnly Issue

namespace Sweep
variable {p : ℕ} [Fact p.Prime] (s : Sweep p)

def acceptsWith (m : ℕ) (pool : List (Sample p)) (N : ℕ) :=
  exclude (Sample.alarm s.base s.margin (s.level m) pool) (prefixAt N)

/-- The finite pool may be chosen after fixing a sufficiently large degree.
The common prefix length still comes last. -/
def Ready := ∀ᶠ m : ℕ in atTop, ∀ pool, ∀ᶠ N : ℕ in atTop,
  s.acceptsWith m pool N = true

end Sweep

structure Together (p : ℕ) where
  jobs : List (Sweep p)
  extra : List (Sample p)

namespace Together
variable {p : ℕ} [Fact p.Prime] (A : Together p)

def pool (m : ℕ) := A.extra ++ A.jobs.flatMap (fun s => s.level m)

omit [Fact p.Prime] in
theorem covers {s : Sweep p} (hs : s ∈ A.jobs) (m : ℕ) : s.level m ⊆ A.pool m :=
  fun _ ha => List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,ha⟩)

def check (m N : ℕ) := A.jobs.all (fun s =>
  s.acceptsWith m (A.pool m) N)

end Together
end ExactPrice.Residue
end
