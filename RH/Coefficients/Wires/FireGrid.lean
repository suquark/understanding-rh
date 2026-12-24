-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Bounds.PaperFace
public import RH.Coefficients.Masks.Proof
public import RH.Coefficients.Wires.FireView
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (t : ℝ)
  (T : Bose R L X) [Finite L] [Finite X]

abbrev fire := P.bose j₀ t T

attribute [local implicit_reducible] map
lemma grid_fire :
    P.graded (T.grid j₀ t) = T.fire P j₀ t := by
  have h : T.grid j₀ t = (T.map j₀).graded t := by
    refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
    exact congrArg (fun z : Signal K L X => (z l).coeff d.1) (T.powers_map j₀ d.2).symm
  rw [h]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
