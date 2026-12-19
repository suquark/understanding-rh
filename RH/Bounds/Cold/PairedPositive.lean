module
public import RH.Bounds.Lower.DemandWeightedScale
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)
variable [Nonempty E] {ι A : Type} [Finite ι] [Nonempty ι] [Finite A] [AddCommGroup A]

omit [Nonempty E] [Nonempty ι] in
lemma fee_center (V : View Plane E) (x : E → A) (s : ι → Finset Plane) (u : Ω) :
    J.readFee V.center 1 x s u = J.maskCost V x s u := by
  unfold readFee
  rw [← View.center_read]
  rfl

open Profile Read
variable (hex : ∀ t : ι → Finset Plane, ∀ᶠ u in G, J.freshCost A t u = value A (mask t))
include hex

/-- Keep one extra label at the contracted site while varying only the read.
The contraction factor multiplies the entire bill, including the copy. -/
lemma contract_copy (V : View Plane E) (x u : E → A)
    (s : ι → Finset Plane) (i : ι) {a : ℝ} (ha : 0 ≤ a) (upper : a ≤ 1) :
    let U := V ⊔ View.copies (scaleSites s a i) u
    ∀ᶠ z in G, J.maskCost U x (scaleSites s a) z ≤
      a * (J.maskCost V x s z + a * ((Cell.hull (s i)).width * log (Nat.card A))) := by
  intro U
  filter_upwards [J.contract_weighted hex (Y:=1) one_ne_zero V.separates_center
    (V.has_center_zero x) (V.has_center_zero u) s i ha upper] with z h
  rw [← View.center_sup_left,J.fee_center,J.fee_center] at h
  exact h

lemma maskCost_nonneg (V : View Plane E) (x : E → A) (s : ι → Finset Plane) :
    ∀ᶠ u in G, 0 ≤ J.maskCost V x s u := by
  filter_upwards [J.weighted_baseline hex (Y:=1) one_ne_zero V.separates_center
    (V.has_center_zero x) s] with u h
  rw [← J.fee_center,readFee]
  exact sub_nonneg.mpr (le_sub_iff_add_le.mpr ((add_comm ..).le.trans h))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
