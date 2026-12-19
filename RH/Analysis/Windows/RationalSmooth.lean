import RH.Primes.Bands.FrobAPI
import RH.Analysis.Windows.DirectDirichlet

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Ordinary

lemma analytic_dLog :
    PrimeAnalytic dLog residue 1 := by
  refine ⟨weighted, ?_, fun p => (dLog_pos p).le, ?_⟩
  · intro z hz
    simp [boundary hz.ge]
  · intro p
    unfold dLog
    have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
    field_simp
    nlinarith [Real.log_pos hp]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
