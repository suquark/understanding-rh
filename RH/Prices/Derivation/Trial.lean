module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Certificates.Elimination.CoverTest
public import RH.Geometry.Grid.FitTable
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


end Certified.Numeric
