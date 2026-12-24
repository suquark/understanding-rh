-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.PrimePowers.Schedule.SectorIncome
public import RH.Bounds.Assembly.DemandPressure
public import RH.Coefficients.Bose.Coeff
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Coefficients.Bose.Face
public import RH.Bounds.PrimePowers.Readout.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Coefficients.Sectors.Basic
public import RH.Coefficients.Sectors.Product
public import RH.Prices.Views.Restrictions
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
public import RH.Coefficients.Sectors.Geometric
public import RH.Bounds.PrimePowers.Sensors.Bose
import all RH.Bounds.PrimePowers.Sensors.Cost
import all RH.Bounds.PrimePowers.Sensors.Sensor
import all RH.Bounds.PrimePowers.Sensors.Bose

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable [PrimeBase K] (Z : Kit K)
variable {L X : Type} [Finite L] [Finite X]
variable (i : ℚ →+* K)
open Thermal.Witness

/- Use the same graded array for the two estimates. Only the
integer certificate needs to read its coefficients before inclusion. -/
omit [NumberField K] [PrimeBase K] [Finite L] [Finite X] in
lemma integer_coeff (T : Bose (𝓞 ℚ) L X) (t : ℝ) :
    ((T.map (ints i)).graded t).coeff = fun l d => i ((T.graded 1).coeff l d) := by
  funext l d
  exact T.graded_map_coeff t (ints i) l d

def seenRate (T : Bose (𝓞 ℚ) L X) (t : ℝ) (n : ℕ) (d : Deg X T.I)
    (u : Unified.Row K) :=
  observation u ((T.map (ints i)).graded t) n d

variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
abbrev pricedSectors (z : ℝ) :=
  ((S.bose V).map (ints i)).graded z

def point (z : ℝ) (r : (pricedSectors i V S z).LiveTest) (u : Unified.Row K) : ℝ :=
  (pricedSectors i V S z).evaluation r u.H - S.dummy z

end Certified.RationalRead.LocalBound.FiniteDemand
end
