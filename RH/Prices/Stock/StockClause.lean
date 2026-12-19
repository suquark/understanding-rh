module
public import RH.Prices.Stock.StockAverage
public import RH.Prices.Stock.StockBeam
public import RH.Prices.Supply.Quick
public import RH.Prices.Fit.FitFace
public import RH.Prices.Supply.Feedback
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
open Patch Filter
namespace ShortFit
namespace Stock
open TensorHeight TensorHeight.Panel
variable {K S T : Type} [Field K]

/-- One listed set of upper distances covers a star. This is already
part of the actual list of comparisons to the far vertices. -/
def Star (w : Cube.Checked.Outline K) :=
  ∃ z : w.B, ∀ i : w.B, (i,z) ∈ w.window.pairs

end Stock
end ShortFit
end
