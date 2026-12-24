import RH.Coefficients.Weights.FireVariable

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window BoseInsertion
open Filter Real

namespace HeatZero

/-! The one-row table assigns zero to every live tensor and gives every
displacement length zero. It satisfies the unnormalized hypotheses.
Two different points rule out calibration, even though the row filter
is nonempty. This tests the separation between the dynamic and fixed rules. -/
abbrev G := (⊤ : Filter Unit)

def blank : Family G (trivAV ℚ) (id : Plane → Plane) where
  val := fun _ _ => 0
  width := fun _ => 0
  length := fun _ _ _ => 0
  exact := {
    mul := fun _ _ => Eventually.of_forall fun _ => (zero_add _).symm
    kernel := fun _ => Eventually.of_forall fun _ => le_rfl
    sum := by
      rintro _ _ _ _ ⟨s,hs,L,supp,T,U,ht,hu,nz⟩ δ hd
      exact Eventually.of_forall fun _ => by simpa using hd.le }
  bounds := {
    nn := fun _ _ => le_rfl
    bounded := fun _ => ⟨0,Eventually.of_forall fun _ => le_rfl⟩
    scalar := fun a ha => Eventually.of_forall fun _ => by rw [trivAV_eq_one ha, log_one]
    label := by
      intro s A _ _ hs δ hd
      apply Eventually.of_forall
      intro u
      unfold PriceDescent.read
      split
      · exact bot_le
      rw [WithBot.coe_le_coe, zero_mul, zero_add]
      exact hd.le }
  channelNear := fun _ _ _ _ _ _ hd => Eventually.of_forall fun _ => by simpa using hd.le
  geometry := .inr {
    shift := fun _ _ => Eventually.of_forall fun _ => rfl
    self := fun _ => Eventually.of_forall fun _ => rfl
    double := fun _ => Eventually.of_forall fun _ => (mul_zero _).symm
    bound := fun _ => ⟨1,zero_lt_one,Eventually.of_forall fun _ => ⟨le_rfl,zero_le_one⟩⟩
    convex := fun _ _ _ _ _ _ _ _ hd => Eventually.of_forall fun _ => by simpa using hd.le }

theorem uncalibrated : ¬ blank.Calibrated := by
  intro cal
  obtain ⟨x,y,h⟩ := exists_pair_ne Plane
  have eq : (0:ℝ) = dist x y := congrFun (congrFun (congrFun cal ()) x) y
  exact (dist_ne_zero.mpr h) eq.symm

theorem uncalibrated_test : G.NeBot ∧ ¬ blank.Calibrated ∧
    SubsetLaw G (fun u v => blank.length u 0 v) :=
  ⟨inferInstance, uncalibrated, blank.subset_law (trivAV_ultra _)⟩

#print axioms uncalibrated_test
end HeatZero
