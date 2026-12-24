module
public import RH.Bounds.PrimePowers.Gain.Statement
public import RH.Primes.Bands.FrobAPI

/-!
The same prime can serve one order at a sample and another order at
the next sample. The prime column is shared across samples. An absent
entry asks only for order zero and has no profile constraint.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain Primes
open scoped Classical
namespace RampGeo

structure Grid (N : ℕ) (d u : ℝ) where
  ρ : ℝ
  δ : ℝ
  positive : 0 < ρ
  margin : 0 < δ
  mesh : Bend.Mesh N d u ρ
  selected : Fin (N+1) → Finset Nat.Primes
  order : Fin (N+1) → Nat.Primes → ℕ

variable {N : ℕ} {d u : ℝ} (A : Grid N d u)

def Grid.ticket (t : Tent) (p : Nat.Primes) (i : Fin (N+1)) : TagRequest :=
  ⟨if p ∈ A.selected i then A.order i p else 0,
    fun g => p ∈ A.selected i → ∀ P : Plane, P 0 ∈ Set.Icc d u →
      |Real.log (P 0) - Real.log (A.mesh.node i)| ≤ A.ρ → t.W (P 0) + A.δ ≤ g P,
    A.δ/2⟩

def Grid.Certified (D : Finset Nat.Primes) (goal : ℝ) : Prop :=
  (∀ i, goal ≤ ∑ p ∈ A.selected i, A.order i p * dLog p) ∧
  ∀ p i, p ∈ A.selected i → p ∈ D

end RampGeo
end
