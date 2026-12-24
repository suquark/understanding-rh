module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Certificates.Elimination.CoverTest
public import RH.Geometry.Grid.Accuracy
public import RH.Geometry.Grid.Geodesic
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Certified.Numeric
structure Trial (I : Type) (n : ℕ) where
  edge : I → I → Fin n
  sums : List (Fin n × Fin n × Fin n)
  clauses : List (Fin n × List (Fin n))
  pairs : List (I × I)
  covers : ∀ p, p ∈ pairs

variable {n : ℕ} {I : Type} (t : Trial I n)
def Trial.products := t.sums.toFinset
def Trial.tests := t.clauses.toFinset.image fun p => (p.1,p.2.toFinset)

open GridApprox
namespace Trial
variable (u : I → Site) (δ : ℚ)

def close (x : Fin n → ℝ) :=
  (∀ i, 0 ≤ x i) ∧
  (∀ p ∈ t.products, x p.2.2 = x p.1 + x p.2.1) ∧
  (∀ p ∈ t.tests, ∃ j ∈ p.2, x p.1 ≤ x j) ∧
  ∀ i j, |x (t.edge i j) - dist (position (u i)) (position (u j))| ≤ (δ:ℝ)

end Trial
end Certified.Numeric
