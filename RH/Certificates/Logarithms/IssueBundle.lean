-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Logarithms.IssueLocal

/-! One job for each submitted target. A repeated job retains the same
semantic identifier, irrespective of the order of its prime tests. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice
namespace ExactPrice.Issue
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

def series (b : List Panel) := ExactPrice.Test.all Panel.test b

noncomputable section
open scoped Classical
def bundleSet (bs : List Panel) := (bs.map (Panel.bundle w)).toFinset

theorem all_local (bs : List Panel) (x : Algebraic.Key K → ℝ) (δ : ℝ) :
    (series bs).holds δ (x ∘ decode w) ↔ ∀ b ∈ bundleSet w bs,
      Asked b.1 b.2.1 b.2.2 δ (x ∘ Algebraic.H) (fun v => x ∘ Algebraic.P b.1 v) := by
  rw [series,ExactPrice.Test.all_ok,bundleSet,mapped]
  exact forall_congr' fun _ => forall_congr' fun _ => Panel.sound ..

end
end ExactPrice.Issue
end
