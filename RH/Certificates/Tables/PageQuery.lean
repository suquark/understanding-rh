module
public import RH.Certificates.Tables.PageRule

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

/-- A query stores exactly the prime and the checked rule. -/
abbrev Query (j : Job) :=
  {a : ↥j.primes × PrimeRule // a.2.check a.1.val.val = true}

def Query.v {j : Job} (q : Query j) := q.val.1
def Query.rule {j : Job} (q : Query j) := q.val.2

def Query.test {j : Job} (q : Query j) : LocalTest RawCode := q.rule.read q.v.val.val

noncomputable section
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

def Query.item {j : Job} (q : Query j) : Unified.Item (j.task w) where
  v := ⟨placeOf w q.v.val,(j.mem w).mpr q.v.property⟩
  B := sites q.rule.needed
  rat := sites_ok _
  t := q.rule.showAt w q.v.val.val
  real := q.rule.sound w (placeOf w q.v.val) q.property
  grid := q.rule.fixed w q.v.val.val

def edge (a b : Grid) : Unified.Edge := ⟨(Survey.site a,Survey.site b),site_fixed a,site_fixed b⟩

theorem Job.place_full (j : Job) (v : ↥(j.task w).primes) :
    ∃ p : ↥j.primes, placeOf w p.val = v.val :=
  ⟨⟨v.val.resPrime,(j.mem w).mp (by rw [placeOf_res]; exact v.property)⟩,
    placeOf_res w v.val⟩

end

end Certified.RationalRead
end
