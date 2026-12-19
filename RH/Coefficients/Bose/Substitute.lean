module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Face

public import RH.Coefficients.Bose.ShiftCost
public import RH.Coefficients.Bose.ShiftBasic

/-!
# The two row-shift bounds

* A shift by arbitrary signals in a system with homogeneous taps in
  the shifted rows and a weight depending only on the unshifted rows. We leave the weight unchanged.
* A shift by signals with zero constant term, with arbitrary weight.
  We shift the weight as well (formal-series substitution).
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Slices

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite X]
  {t : ℝ}

/-! ## Shifts with independent weight -/

open MvPolynomial in
/-- Write a polynomial as a `Y` polynomial with series coefficients.
Translating it implements the substitution on the original polynomial. -/
private lemma slice_polynomial (z : Y → Signal K L X) (l : L) (p : MvPolynomial (X ⊕ Y) K) :
    ∃ q, embed q = (p : MvPowerSeries (X ⊕ Y) K) ∧
      embed (translate (fun y => (z y l : MvPowerSeries X K)) q) =
        ↑(aeval (fun i => Signal.shiftVar z i l) p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨C (MvPowerSeries.C x), ?_⟩
    rw [translate_C, embed_C, MvPowerSeries.rename_C, aeval_C]
    exact ⟨(coe_C _).symm, (coe_C _).symm⟩

  | add _ _ ih ih' =>
    obtain ⟨q, hq, ht⟩ := ih
    obtain ⟨q', hq', ht'⟩ := ih'
    exact ⟨q + q', by simp only [map_add, coe_add, hq, ht, hq', ht', and_self]⟩
  | mul_X _ i ih =>
    obtain ⟨q, hq, ht⟩ := ih
    rw [map_mul, aeval_X, coe_mul, coe_mul, coe_X]
    rcases i with x | y
    · exact ⟨q * C (MvPowerSeries.X x), by
        simp [hq, ht, embed_C, Signal.shiftVar, Signal.var_apply]⟩
    · refine ⟨q * MvPolynomial.X y, ?_⟩
      simp [hq, ht, embed_X, embed_C, Signal.shiftVar, Signal.var_apply,
        Signal.rename_apply, MvPowerSeries.rename_coe, add_comm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
