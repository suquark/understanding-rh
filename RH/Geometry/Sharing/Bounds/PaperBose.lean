module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Bounds.PaperReader
public import RH.Coefficients.Bose.Coeff
import all RH.Coefficients.Bose.Products
import RH.Coefficients.Sectors.Split
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
attribute [local implicit_reducible] prod map
variable {R L L' X Y : Type} [CommRing R] [Finite X] [Finite Y]
  (T : Bose R L X) (U : Bose R L' Y) (t : ℝ)

variable {K : Subfield ℂ} [NumberField K] [Finite L] [Finite L']
  (Z : Kit K) (j : R →+* K)

def reader := ((T.map j).graded t).reader Z

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
