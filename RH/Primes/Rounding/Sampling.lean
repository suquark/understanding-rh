-- Modified for the binary proof. See NOTICE.
module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! At most one selected index contributes to a sum. -/
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι : Type*}

public theorem sum_ite_le_unique {I : Finset ι} {p : ι → Prop} [DecidablePred p]
    {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ I, p i → f i ≤ M)
    (hu : ∀ i ∈ I, p i → ∀ j ∈ I, p j → i = j) :
    (∑ i ∈ I, if p i then f i else 0) ≤ M := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simpa [hpi] using hf i hi hpi
    · intro j hj hne
      exact ite_eq_right (fun hpj ↦ hne (hu _ hj hpj _ hi hpi))
  · push Not at h
    rw [sum_eq_zero (fun i hi ↦ ite_eq_right (h i hi))]
    exact hM

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
