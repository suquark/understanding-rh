module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Grading.FromGlobal
public import RH.Coefficients.Grading.SectorFamilyProduct
public import RH.Coefficients.Grading.SectorFamilyReindex
public import RH.Geometry.Sharing.Lanes.PaperVisible
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K : Subfield ℂ} [NumberField K] {L X I : Type} [Finite L] [Finite X] [Finite I]
  (Z : Kit K)
variable {L' Y J : Type} [Finite L'] [Finite Y] [Finite J]
  (a : Graded K L X I) (b : Graded K L' Y J)

open Panel

def reader := showRows (plus Z) a.reading

theorem reader_eq : a.reader Z = (TrivialFamily.column Z).graded a := by
  unfold reader PriceDescent.Window.Family.graded
  rw [TrivialFamily.grade]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
