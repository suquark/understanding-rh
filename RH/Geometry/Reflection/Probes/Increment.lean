module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Probes.Implementation
public import RH.Geometry.Reflection.Probes.Model
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Geometry.Integration.Quote
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Bounds.PrimePowers.Readout.Read
import RH.Bounds.PrimePowers.Gain.Path
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
import RH.Coefficients.Bose.TapPL

/-!
# Cost increment for one probe

Consider any implementation `M` after adding a probe. On a world
realizing the old probes to precision δ/(2(k+1)), replay the given derivation
with loss coefficient k. This reaches the new signal to precision δ/2.
Adding `M` there costs at most the finite allowance for the deficit
between that bound and the probe. The margin of `M` takes care of all
precision errors.

Hence the rate for `M` is bounded by this allowance plus the rate for
some implementation of (just) the old probes.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E : Type}

/-- A piecewise linear request gives one specified lower reading. No
choice of the witness contained in Reach is needed for pricing. -/
private theorem lower_read {I : Type} {V : Bose (ZMod q) E I}
    {z : Signal (ZMod q) E I} {ε : ℝ} {v : PL} (h : Reach V z v ε) :
    V.Read z (v - PL.const ε) := by
  rcases h with he | ⟨u,hu,hv⟩
  · rw [he]
    exact .zero _
  exact hu.mono fun P => sub_le_iff_le_add.mpr ((le_max_left _ _).trans (hv P))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
