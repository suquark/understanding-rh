module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Addition.Invariant
import RH.Digits.Comparison.ApertureMass
import RH.Digits.Labels.Representation
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Arithmetic.Residue

/-!
# Adding a digit

The main result here is `Attainable.advance`. We can update the accumulator by
multiplying in a digit tensor and adding its `z` signal to `w`.

For the ledger estimate we'd like to profit from the `o` signal, the one
used in the weighted price estimate. Peel lets us replace `z` with `o` (scaled by
`β_j`) when estimating the new read cost. Now the short exact sequence
for a digit lets us split off the shallower read, already accounted for
at the previous step. And we can afford the interference of that shallower
read with our new digit, thanks to the triangularity estimate.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}

variable {D : ℕ} {d : Digit s} {r : ReadFrame}

variable {E F : Type} {n : ℕ}

section sum

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma charge_sum (a : ι → Low Q E) (b : κ → Low Q E) :
    charge (Sum.elim a b) = charge a + charge b :=
  Fintype.sum_sum_type _

variable {a : ι → Low Q E} {b : κ → Low Q E}

/-- Combining two batches, with added budgets. -/
private lemma low_sum {V : View Plane E} {M B M' B' : ℝ}
    (ha : LowOK V n a M B) (hb : LowOK V n b M' B')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    LowOK V n (Sum.elim a b) (M + M') (B + B') := by
  have ha' := ha.mono le_rfl (le_add_of_nonneg_right hB')
  have hb' := hb.mono le_rfl (le_add_of_nonneg_left hB)
  exact {
    holds := Sum.forall.mpr ⟨ha.holds, hb.holds⟩
    budget := by rw [Fintype.sum_sum_type, mul_add]; exact add_le_add ha.budget hb.budget
    card := by rw [Fintype.card_sum, Nat.cast_add, mul_add]; exact add_le_add ha.card hb.card
    v_le := Sum.forall.mpr ⟨ha'.v_le, hb'.v_le⟩
    inv_s_le := Sum.forall.mpr ⟨ha'.inv_s_le, hb'.inv_s_le⟩
    card_S_le := Sum.forall.mpr ⟨ha'.card_S_le, hb'.card_S_le⟩
  }

end sum

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
