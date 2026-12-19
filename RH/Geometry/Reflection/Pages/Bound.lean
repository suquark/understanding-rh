-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Reflection.Lanes.PairTest
import RH.Geometry.Reflection.Geometry.CapacityContraction
import RH.Geometry.Reflection.Pages.Pages
import RH.Tensor.Wires.Basic
import RH.Tensor.Cost.Labels
import RH.Geometry.Reflection.Geometry.CapacityCone
import RH.Geometry.Reflection.Geometry.CapacityVertical
import RH.Geometry.Reflection.Geometry.DirectFit
import RH.Digits.Recovery.Lower.Rate
import RH.Geometry.Reflection.Geometry.TriLower
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Labels.Holds
import RH.Geometry.Reflection.Pages.Spec
import RH.Geometry.Reflection.Twist.TwistSpec
import RH.Geometry.Reflection.Pages.Presentation
import RH.Geometry.Reflection.Pages.Gain
import RH.Prices.Rules.Defs


/-! Parameters for the mirror comparison. -/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

def sites (K₁ S : Finset Plane) : Option K₁ → Pages S :=
  Twist.double Subtype.val revealSite S

lemma pos_log_q {q : ℕ} [Fact q.Prime] : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (Fact.out : q.Prime).one_lt)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
