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
import RH.Bounds.PrimePowers.Readout.Read
import RH.Bounds.PrimePowers.Gain.Path
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
import RH.Coefficients.Bose.TapPL

/-!
# A read for the probe cost comparison

For a piecewise linear request v, `lower_read` extracts the read
at v − ε from a proof of reach to precision ε. In `extend_band`,
the sum K of the error counts for the requested signals determines
the input precision δ/(2(K+1)). Each error count times this precision
is less than δ/2, leaving room for the auxiliary splits.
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
