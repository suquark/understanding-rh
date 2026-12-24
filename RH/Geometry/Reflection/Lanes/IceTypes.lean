-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Reflection.Lanes.IceBlock
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real Equiv
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

lemma score_power (x : Obj K Plane) (n : ℕ) :
    ∀ᶠ a in G, J.score a (x^n) = n * J.score a x := by
  rcases eq_or_ne x 0 with rfl|hx
  · cases n with
    | zero => simpa using score_unit J
    | succ n => simp [zero_pow]
  exact J.score_pow hx n

end LocalMirror.IceLane
end
