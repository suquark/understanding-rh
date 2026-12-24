module
public import RH.Bounds.PrimePowers.Sensors.Cost
public import RH.Bounds.PrimePowers.Sensors.Sensor
import all RH.Bounds.PrimePowers.Sensors.Sensor

/-! The one-copy bound for the actual coefficient table. The side taps,
when present, are powers of the row variable only. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Real MvPolynomial Graded

variable {L : Type} (S : Sensors (𝓞 ℚ) L) (V : View Plane L) (h R : S.I → ℝ)

/-- One degree budget for the old and new sensors. Definitionally the
same row and tap budgets as in the fixed sensor placement. -/
abbrev sensorBudget (W : ℝ) :=
  budget (S.bose V) (Sum.elim Empty.elim fun y => h y.1 + R y.1)
    (Sum.elim Empty.elim fun y => h y.1 + R y.1 +
      Sum.elim (fun _ => exp (-R y.1)) (fun _ => exp (-W)) y.2)

def sensorRatio (W : ℝ) : (Empty ⊕ Σ i, (S.masks i).Tap) → ℝ :=
  Sum.elim Empty.elim fun y =>
    Sum.elim (fun _ => headRatio (R y.1)) (fun _ => exp (-exp (-W))) y.2

def sensorCost (W : ℝ) :=
  labelCost L + ∑ᶠ i, -log (1 - sensorRatio S R W i)

lemma sensorRatio_lt_one (W : ℝ) (i) : sensorRatio S R W i < 1 := by
  rcases i with i | ⟨i, f | ⟨y,g⟩⟩
  · exact i.elim
  · exact headRatio_lt_one _
  · exact exp_lt_one_iff.mpr (neg_lt_zero.mpr (exp_pos _))

private lemma tap_ratio (W : ℝ)
    (hz : ∀ j l (v : InfinitePlace ℚ), v (S.z j l) ≤ exp (h j))
    (v : InfinitePlace ℚ) (j : Taps S) (l : L) (k : ℕ) :
    l1 (normIntegral v) (radius ∘ rowBudget S h R) ((S.bose V).tap j l ^ k) *
      exp (-tapBudget S h R W j) ^ k ≤ sensorRatio S R W j ^ k := by
  rcases j with j | ⟨i, f | ⟨y, g⟩⟩
  · exact j.elim
  · let row (y : (S.masks i).Y) : Rows S := .inr ⟨i, y⟩
    change l1 (normIntegral v) (radius ∘ rowBudget S h R)
      (((Signal.rename (Sum.inl : Empty → Rows S) (Signal.C (S.z i)) -
        ∑ y, Signal.var (L := L) (R := 𝓞 ℚ) (row y)) l) ^ k) *
      exp (-(h i + R i + exp (-R i))) ^ k ≤ headRatio (R i) ^ k
    rw [Signal.rename_C, Fintype.sum_unique]
    exact affine_power v _ (row default) _ _ rfl _ (hz i l v) k
  · let n := l1 (normIntegral v) (radius ∘ rowBudget S h R)
    change n (X (Sum.inr ⟨i, y⟩) ^ k) * exp (-(h i + R i + exp (-W))) ^ k ≤
      exp (-exp (-W)) ^ k
    refine (mul_le_mul_of_nonneg_right
      (map_pow_le_pow' (show n 1 ≤ 1 by simp [n]) _ _) (pow_nonneg (exp_pos _).le _)).trans ?_
    unfold n
    rw [← mul_pow,l1_X, map_one, one_mul]
    change (exp (h i + R i) * _) ^ k ≤ _
    rw [← exp_add, show h i + R i + -(h i + R i + exp (-W)) = -exp (-W) by ring]

theorem sensor_mass [Finite L] (W : ℝ)
    (hz : ∀ j l (v : InfinitePlace ℚ), v (S.z j l) ≤ exp (h j))
    (v : InfinitePlace ℚ)
    (u : Finset (L × Deg (Empty ⊕ Σ j, (S.masks j).Y) (S.bose V).I)) :
    ∑ p ∈ u, v (((S.bose V).graded 1).coeff p.1 p.2) *
        exp (-sensorBudget S V h R W p.2) ≤ exp (sensorCost S R W) :=
  table_ratios (S.bose V) (rowBudget S h R) (tapBudget S h R W)
    (sensorRatio S R W) (sensorRatio_lt_one S R W) v (tap_ratio S V h R W hz v) u

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
