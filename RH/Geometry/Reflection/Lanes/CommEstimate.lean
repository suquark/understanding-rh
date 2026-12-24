import RH.Geometry.Reflection.Lanes.CommPrice
import RH.Geometry.Reflection.Lanes.CommPass
import RH.Geometry.Reflection.Lanes.GateSum
import RH.Geometry.Reflection.Lanes.IceLane

/-! The two arms need one binary sum on the three lower sites.
Retaining the even monomials loses one horizontal bit. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter LocalMirror.IceLane Twist
open scoped Classical
noncomputable section
namespace BinaryExplicit.Comm
variable {Ω : Type*} {G : Filter Ω} (J : Ice G K)
variable {E : ℝ} (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]

omit [DecidableEq X] in
theorem aux_price {η : ℝ} (he : 0 < E) (hη : 0 < η) :
    let Y := 9*E^2/η
    ∀ᶠ u in G, J.score u (aux E Y X) ≤ (Y+η/2)*bits X + (6*E+Y) := by
  intro Y
  have ha : (Layout.atom (left E) X).Local (endpoints E X) toA :=
    fun _ _ _ h => ⟨fun e => congrArg some (h e),fun _ => rfl⟩
  have hb : (Layout.atom (right E) X).Local (endpoints E X) toB :=
    fun _ _ _ h => ⟨fun _ => rfl,fun e => congrArg some (h e)⟩
  filter_upwards [J.score_res (send E Y _ _ ha),J.score_res (send E Y _ _ hb),
    wire_price J (foot Y) (left E) X, wire_price J (foot Y) (right E) X,
    J.score_binary (Finset.insert_nonempty ..) _ (aux_supp E Y X) (arm toA) (arm toB)]
    with u a b ca cb cost
  rw [ca] at a
  rw [cb] at b
  exact cost.trans (add_le_add (max_le
    (a.trans (mul_le_mul_of_nonneg_right (to_left he hη) (bits_nonneg X)))
    (b.trans (mul_le_mul_of_nonneg_right (to_right he hη) (bits_nonneg X))))
    (fee he (by unfold Y; positivity)))

theorem direct_price {η : ℝ} (he : 0 < E) (hη : 0 < η) :
    ∀ᶠ u in G, 6*E * bits (H X) + (E - η/2) * bits X ≤
      J.score u (cv (E • tip) (axis E) (v (X:=X))) + (12*E + 9*E^2/η) := by
  let Y := 9*E^2/η
  have hy : 0 < Y := by unfold Y; positivity
  have size := bits_congr (pairEquiv (Classical.arbitrary X))
  rw [bits_prod,bits_bool] at size
  filter_upwards [J.score_res (direct E Y X), goal_price J he hy X,
    score_mul_le J (cv (E • tip) (axis E) (v (X:=X))) (aux E Y X), aux_price J X he hη] with u a b c d
  rw [b] at a
  rw [← size]
  change _ ≤ _ + (12*E + Y)
  linarith only [a,c,d]

end BinaryExplicit.Comm
