import RH.Geometry.Reflection.Lanes.IceTypes
import RH.Geometry.Reflection.Lanes.GateSum
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

variable {X : Type} [Finite X] {s : Finset Plane} (hs : s.Nonempty)
    (L : Layout Plane X) (sub : L.supp ⊆ s)
include hs sub

lemma capped {I : Type} [Fintype I] [Nonempty I] (T : I → X → K) (C : Ω → ℝ)
    (cap : ∀ i, ∀ᶠ u in G, J.score u (Raw.of L (T i)).obj ≤ C u) :
    ∀ᶠ u in G, J.score u (Raw.of L (∑ i, T i)).obj ≤ C u + (1 + bits I) * Flat.width s := by
  let m := Nat.clog 2 (Fintype.card I)
  have cost : (m:ℝ) ≤ 1 + bits I := by
    have h := Certified.Watch.Width.padded_depth (Fintype.card_pos (α:=I)) 1
    rw [pow_one,Nat.cast_one,one_mul] at h
    rw [bits_eq,Real.logb,← div_self Ice.logTwo.ne', ← add_div]
    exact (le_div_iff₀ Ice.logTwo).mpr (by simpa only [m,one_mul] using h)
  filter_upwards [J.score_sum hs L sub T,eventually_all.mpr cap] with u ⟨i,h⟩ g
  exact h.trans (add_le_add (g i) (mul_le_mul_of_nonneg_right cost (J.laws.nn s hs)))

end LocalMirror.IceLane
end
