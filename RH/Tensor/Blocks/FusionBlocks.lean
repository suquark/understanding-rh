module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Basic
@[expose] public section

/- Each transition represents p successive differentiations. A transition
that is not a multiple of p must raise the degree by at least p(p-1). -/
namespace FiniteBlocks
open Finset

variable {R : Type*} [CommRing R] {p : ℕ} (A : ℕ → ℕ → R)

/-- The second argument is the current degree. The highest possible source
for the next coefficient of degree i is i+p. -/
def column (p : ℕ) (A : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, i => if i = 0 then 1 else 0
  | b+1, i => ∑ j ∈ range (i+p+1), A j i * column p A b j

end FiniteBlocks
