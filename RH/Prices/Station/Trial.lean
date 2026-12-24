-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Station.TrialLaw

/-! A page is inspected only through a finite list of tests. A test is
denominated in natural logarithms and is imposed at zero error. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

open Certified.RationalRead.LocalBound.FiniteDemand

abbrev Slip (_Z : Kit K) := {t : ExactPrice.Test (Obj K Plane) // Recipe t}

def trial : Filter (Obj K Plane → ℝ) where
  sets := {s | ∃ r : Finset (Slip Z), ∀ v : Obj K Plane → ℝ, (∀ x, 0 ≤ v x) →
    (∀ t ∈ r, t.val.holds 0 (natPage v)) → v ∈ s}
  univ_sets := ⟨∅,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨r,h⟩ sub
    exact ⟨r,fun v n o => sub (h v n o)⟩
  inter_sets := by
    rintro _ _ ⟨r,h⟩ ⟨s,g⟩
    exact ⟨r ∪ s,fun v n o =>
      ⟨h v n (fun t ht => o t (Finset.mem_union_left _ ht)),
       g v n (fun t ht => o t (Finset.mem_union_right _ ht))⟩⟩

theorem trial_nn : ∀ᶠ p in trial Z, ∀ x, 0 ≤ p x :=
  ⟨∅,fun _ h _ => h⟩

theorem trial_ask {t : ExactPrice.Test (Obj K Plane)} (ok : Recipe t) :
    ∀ᶠ v in trial Z, t.holds 0 (natPage v) :=
  ⟨{⟨t,ok⟩},fun _ _ h => h ⟨t,ok⟩ (Finset.mem_singleton_self _)⟩

end Certified.Watch
end
