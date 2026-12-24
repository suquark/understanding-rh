-- Modified for the binary proof. See NOTICE.
module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Primes.Rounding.Sampling
public import RH.Primes.Bands.Scale
import RH.Primes.Rounding.CodeSeparate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real

namespace Round

open Finset

private theorem weight_bound {b X v : ℝ} (hb : 0 < b) (hX : 0 < X)
    (hlog : log (X * b ^ 2) ≤ b) (h : X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2) :
    log v / v ≤ b ^ 3 / X := by
  have hv : 0 < v := (show 0 < X / b ^ 2 by positivity).trans_le h.1
  calc
    _ ≤ b / (X / b ^ 2) := div_le_div₀ hb.le ((log_le_log hv h.2).trans hlog)
      (by positivity) h.1
    _ = _ := by field_simp

end Round
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
