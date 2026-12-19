module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Width.Width
public import RH.Bounds.PrimePowers.Readout.Box
public import RH.Bounds.PrimePowers.Readout.Tent
public import RH.Bounds.PrimePowers.Readout.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Bounds.PrimePowers.Readout.Change
public import RH.Bounds.PrimePowers.Sensors.Defs
import RH.Tensor.Layout.Geometry
import RH.Bounds.PrimePowers.Readout.Interpolate
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Bounds.PrimePowers.Readout.Read
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
import RH.Digits.Labels.CenteredPrice

/-!
# Shared-index amplification estimate

Work at finite scale. For the desired copy, combine each original system
with a catalyst, then take powers. These are the target labels. The source
labels also have an auxiliary interpolation index (one across the whole
power).

* Source classical information: add copies of the interpolation index
  at the desired site and extremes of the small range, and copy the
  masked output vector (the values `z' = z + c*w`) at the desired site.
* Source masks: then supply the catalyst masks too at no extra cost.
* Decode the target information via interpolation.
* Apply additivity.
-/

open OAI.NumberTheory.Transcendence.Tensor Real
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R K L : Type} [CommRing R] [Field K]

open scoped Classical

/-- One independent scalar, simultaneously accessible at all three sites. -/
@[expose] public def indexSites (d : ℝ) (s : Plane) : Finset Plane :=
  {-d • axis, d • axis, s}

@[expose] public def indexWidth (d : ℝ) (s : Plane) : ℝ :=
  (Cell.hull (indexSites d s)).width

public lemma indexWidth_le (d : ℝ) (s : Plane) :
    indexWidth d s ≤ 2 * |d| + ‖s‖ := by
  simp only [indexWidth, indexSites, Cell.hull_insert, Cell.hull_singleton]
  refine (Cell.width_sup_le _ _).trans ?_
  have h := Cell.width_sup_le (Cell.seg (d • axis)) (Cell.seg s)
  simp only [Cell.width_seg, norm_smul, Real.norm_eq_abs, abs_neg, norm_axis, mul_one] at h ⊢
  linarith

/-- A single proposed copy: the system, box data and signal,
site to copy to, bound on relevant sensor sites. -/
public structure Lane (R L : Type) [CommRing R] where
  S : Sensors R L
  b : Box R
  w : L → b.W
  s : Plane
  d : ℝ
  used : List Tent
  checked : ∀ i, S.Has (fun l => (w l : R)) (used.get i) ∧ (used.get i).Small d

namespace Lane

variable (r : Lane R L)

variable (t : ℝ)

@[expose] public section

/-- Sensors relevant for recovering the copy, used to define the catalyst. -/
abbrev Relevant :=
  Fin r.used.length

def catalyst (i : r.Relevant) := (r.used.get i).catalyst r.s

theorem catalyst_neg (i : r.Relevant) : (r.catalyst i).profile 0 < 0 :=
  (r.used.get i).catalyst_neg r.s

end

/-! ### Labels -/

end Lane
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
