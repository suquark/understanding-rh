import RH.Geometry.Reflection.Pages.Bound
import Mathlib.Analysis.Normed.Affine.AddTorsor
import RH.Geometry.Grid.Geodesic
import RH.Geometry.Reflection.Pages.Pages
import RH.Geometry.Integration.Width
import RH.Tensor.Wires.Basic
import RH.Tensor.Cost.Labels
import RH.Tensor.Wires.Triangle
import RH.Tensor.Wires.Restriction
import RH.Prices.Rules.Reveal
import RH.Tensor.Wires.Powers
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RH.Tensor.Wires.MeanWidth
import RH.Geometry.Grid.Plane
import RH.Digits.Recovery.Low.PairedDigit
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

lemma score_label (s : Finset Plane) :
    ∀ᶠ u in G, J.score u (Raw.label K (Subtype.val : s → Plane) (Fin 2)).obj =
      Flat.width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · have h : (1 : Obj K Plane).Res (Raw.label K (Subtype.val : (∅ : Finset Plane) → Plane) (Fin 2)).obj := by
      apply Obj.Res.pure one_ne_zero
      exact Layout.At.pure (s:=0) (fun _ _ _ => congrArg _ (Subsingleton.elim ..))
    filter_upwards [J.score_res h,J.laws.unit,J.score_nn (Raw.label K
      (Subtype.val : (∅ : Finset Plane) → Plane) (Fin 2)).obj] with u p e n
    rw [J.score_pos u one_ne_zero] at p
    change _ ≤ J.val u 1 / log 2 at p
    rw [e,zero_div] at p
    rw [Flat.Cap.empty_width]
    exact le_antisymm p n
  filter_upwards [J.exact_header (Fin 2) s hs] with u eq
  rw [J.score_pos u (Raw.label_ne _ _ _)]
  change J.val u (header K s (Fin 2)) / Real.log 2 = _
  rw [eq,Nat.card_fin,Nat.cast_ofNat,mul_div_cancel_right₀ _ logTwo.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
