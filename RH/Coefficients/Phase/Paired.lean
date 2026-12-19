module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Exchange.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Coefficients.Bose.ShiftBasic
import RH.Coefficients.Bose.API

/-!
Translating the two new rows keeps all previous taps and recovers the
distinguished tap by subtracting the translated signal.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation

variable {R L X : Type} [CommRing R]
  {T : Bose R L X} {A J B : Pair}

section Translate

variable {z : Bool → Signal R L X}

private lemma embeds_shifted :
    T.Embeds ((T.paired A J B).shift z) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := by
    rw [← Signal.shift_rename z]
    exact Bose.Taps.tap (T := (T.paired A J B).shift z) (Sum.inl i)

public lemma embeds (T : Bose R L X) (A J B : Pair) :
    T.Embeds (T.paired A J B) Sum.inl :=
  (T.embeds_addRows _).trans (Bose.embeds_addTaps ..)

/-- The shifted system can restore the tap of u at J. -/
private lemma restore (hJ : T.Taps (z false) J) :
    (T.paired A J B).Embeds ((T.paired A J B).shift z) id := by
  refine Bose.embeds_id le_rfl rfl ?_
  rintro (i | _)
  · exact (embeds_shifted (T := T)).tap i
  · let V := (T.paired A J B).shift z
    have shifted : V.Taps (Signal.shift z (Signal.var (.inr false))) J :=
      Bose.Taps.tap (T := V) (Sum.inr ())
    change V.Taps (Signal.var (.inr false)) J
    simpa [Signal.shift_var, Signal.shiftVar] using shifted.sub (embeds_shifted.taps hJ)

end Translate

end OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
