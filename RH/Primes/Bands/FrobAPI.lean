module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]

public lemma dLog_pos (p : Nat.Primes) : 0 < dLog p := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact mul_pos (div_pos (sub_pos.mpr hp) (by positivity)) (Real.log_pos hp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
