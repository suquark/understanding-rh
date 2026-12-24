-- Modified for the binary proof. See NOTICE.
import RH.Geometry.Reflection.Twist.TwistMatching
import RH.Geometry.Reflection.Pages.Presentation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import RH.Geometry.Grid.Geodesic
import RH.Geometry.Reflection.Pages.Pages
import RH.Geometry.Integration.Width
import RH.Tensor.Wires.Basic
import RH.Tensor.Cost.Labels
import RH.Tensor.Wires.Restriction
import RH.Prices.Rules.Basic
import RH.Prices.Rules.Soft
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RH.Bounds.Cold.IceMany
import RH.Primes.Bands.BandOps
import RH.Geometry.Integration.Cancel
import RH.Digits.Recovery.Depth.Supports
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open Filter Topology Real
open scoped Classical
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

lemma score_edge (a c : Plane) :
    ∀ᶠ u in G, J.score u (Raw.edge K a c (Fin 2)).obj = dist a c := by
  filter_upwards [J.channel a c (Fin 2)] with u eq
  rw [J.score_pos u (Raw.edge_ne _ _ _ _)]
  change J.val u (link K a c (Fin 2)) / Real.log 2 = _
  rw [eq,Nat.card_fin,Nat.cast_ofNat,mul_div_cancel_right₀ _ logTwo.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
