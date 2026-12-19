module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Low.Accounts
public import RH.Bounds.PrimePowers.Low.Reach
public import RH.Prices.Rules.ProductFormula
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Digits.Arithmetic.Defs
public import RH.Prices.Views.Expansion
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Bounds.PrimePowers.Readout.Read
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
import RH.Geometry.Integration.Quote
import RH.Bounds.PrimePowers.Sensors.Read
import RH.Bounds.PrimePowers.Sensors.Holds
import RH.Coefficients.Bose.TapPL

/-!
# Low sensor expenses

For each sensor the signal is fixed before we evaluate its profile.
All grid points for this signal have the same allowance. The installation
estimate and the cost of lowering the intercepts each spend it once.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open Real NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace LowSensors.Resolution

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E ι : Type} [Fintype ι]
variable {r : Resolution} {b B M : ℝ} {n : ℕ}
variable {V : View Plane E} {lows : ι → Low Q E}
variable (ht : r.Tuned (log Q.q) B b) (hok : LowOK V n lows M B)

include hok

/-- Read common to all comparison systems, on a given low signal. -/
private lemma read_support [Finite E] (S : Sensors (𝓞 K) E) (i : ι) :
    (S.bose V).Read (Signal.C (lows i).x) (lows i).cell.support :=
  Bose.Read.sup' _ (fun _ hx => .tap (.holds
    (hok.holds i _ ((lows i).cell.vertices_subset hx))))

include ht

private lemma error : ∑ _ : ι, (1 / B) ≤ n := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  exact (div_le_iff₀ ht.bound_pos).mpr hok.card

private lemma entropy_sum :
    4 * ∑ ij : (r.sensors lows).I, exp (-(3 * b)) / ((lows ij.1).s / 2) ≤ n := by
  change 4 * (∑ ij : Σ i, r.Index (lows i).S, _) ≤ _
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ =>
    r.mesh_entropy _ ht (hok.card_S_le i) (hok.inv_s_le i)).trans (error ht hok)

end LowSensors.Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
