-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Bose.Coeff
public import RH.Coefficients.Bose.Label
public import RH.Coefficients.Bose.Gates
public import RH.Coefficients.Sectors.Split
public import RH.Geometry.Sharing.Lanes.PaperPanel
public import RH.Coefficients.Grading.SectorFamilyPower
public import RH.Coefficients.Grading.SectorFamilyProduct
public import RH.Coefficients.Grading.SectorFamilyReindex
public import RH.Certificates.Unified.UnifiedBase
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {K : Subfield ℂ} [NumberField K] {R L X Y : Type} [CommRing R]

section
variable {F : Type} [Field F] (j : R →+* F)

def plain (T : Bose R L X) (l : L) (d : Deg X T.I) : F :=
  MvPolynomial.lcoeff F d.1 (Signal.atLabel j l (T.powers d.2))

def grid (T : Bose R L X) (t : ℝ) : Graded F L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.plain j
end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
