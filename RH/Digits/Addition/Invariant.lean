module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Comparison.Frame
public import RH.Digits.Addition.Estimates
public import RH.Digits.Labels.Mask
public import RH.Digits.Labels.Read
import RH.Digits.Arithmetic.Basic

/-!
# Digit sum invariant

We build up a tensor with low signals, outputs `y`, and a running
signal `w`, initially `y`. After accumulation, `w` will be shared.

In `Progress`, the tag, width and budget conditions do not depend
on any sharing of `w`. But the price estimate includes the hypothetical cost
of reading `w` to the current precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable (Q : DigitPrime K)

/-- Coefficient of price losses. -/
def penalty : ℝ :=
  4 + log Q.q

/-- Required progress per lane, on reaching depth `j`. -/
def quota (plan : Plan) (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  ((j : ℝ) + plan.extra / (100 : ℝ)) * apertureMass * log Q.q -
    credit s.N j * penalty Q

/-- Reduce a family of signals, treating it as a single vector signal. -/
def residue {E : Type} {n : ℕ} (j : ℕ) (w : Fin n → E → 𝓞 K) (e : E) (i : Fin n) :
    ZMod (Q.q ^ j) :=
  Q.red j (w i e)

lemma log_q_pos : 0 < log Q.q :=
  log_pos (by exact_mod_cast Q.q_one_lt)

lemma penalty_nonneg : 0 ≤ penalty Q :=
  add_nonneg (by positivity) (log_q_pos Q).le

lemma log_card_fin_fun (n : ℕ) (A : Type) :
    log (Nat.card (Fin n → A)) = n * log (Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]

lemma log_card_vec (q j n : ℕ) :
    log (Nat.card (Fin n → ZMod (q ^ j))) = n * (j * log q) := by
  rw [log_card_fin_fun, Nat.card_zmod, Nat.cast_pow, log_pow]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
