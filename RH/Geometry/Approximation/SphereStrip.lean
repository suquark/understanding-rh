module
public import RH.Geometry.Approximation.SphereUnit

/-! A positive-part majorant for a strip about a threshold, in terms
of its width and the distance from the centre to the origin. -/
@[expose] public noncomputable section
open Real Set Filter ArcCost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology RealInnerProductSpace
namespace SphereGrid

lemma Mean.inside (v : Plane) {a : ℝ} (h : 0 < ‖v‖) (ha : |a| ≤ ‖v‖) :
    Mean (fun u => (⟪v,u⟫-a)⁺) ((‖v‖-a)^2/(4*‖v‖)) := by
  rcases le_or_gt 0 a with p|p
  · simpa only [price,posPart_of_nonneg (sub_nonneg.mpr (abs_le.mp ha).2)]
      using Mean.positive p v
  have k := (((Mean.positive (neg_pos.mpr p).le (-v)).add
    (Mean.positive le_rfl v)).sub (Mean.positive le_rfl (-v))).sub (Mean.const a)
  simp only [inner_neg_left,norm_neg,sub_zero] at k
  convert k using 1
  · ext u
    simp only [posPart_def]
    grind
  · rw [add_sub_cancel_right,price,posPart_of_nonneg (by linarith [(abs_le.mp ha).1] :
      0 ≤ ‖v‖ - -a)]
    field_simp
    ring

theorem strip (Y : Plane) {j s : ℝ} (hy : 0 < ‖Y‖) (hj : 2*|j| ≤ ‖Y‖)
    (hs : 0 < s) :
    ∃ E : Plane → ℝ, Mean E (4*s/‖Y‖) ∧
      ∀ u, 0 ≤ E u ∧ (|⟪Y,u⟫+j| ≤ s → 1 ≤ E u) := by
  rcases le_or_gt ‖Y‖ (4*s) with hi|hi
  · exact ⟨_, Mean.const _, fun _ => ⟨by positivity,
      fun _ => (one_le_div hy).mpr hi⟩⟩
  have a := neg_le_abs j
  have b := le_abs_self j
  have p (b : ℝ) (k : |b| ≤ ‖Y‖) := Mean.inside Y hy k
  have l := p (-j-2*s) (by rw [abs_le]; constructor <;> linarith)
  have m := p (-j) (by rw [abs_neg]; linarith)
  have r := p (-j+2*s) (by rw [abs_le]; constructor <;> linarith)
  have z := ((l.sub (m.mul 2)).add r).mul (2/s)
  have cap (x : ℝ) : (x-(-j-2*s))⁺ - 2*(x- -j)⁺ + (x-(-j+2*s))⁺ =
      (2*s-|x+j|)⁺ := by
    simp only [posPart_def,abs_eq_max_neg]
    grind
  simp only [cap] at z
  refine ⟨fun u => (2/s)*(2*s-|⟪Y,u⟫+j|)⁺, ?_, ?_⟩
  · convert z using 1
    field_simp
    ring
  intro u
  refine ⟨mul_nonneg (by positivity) (posPart_nonneg _),fun hu => ?_⟩
  dsimp only
  rw [posPart_of_nonneg (by linarith : 0 ≤ 2*s-|⟪Y,u⟫+j|)]
  field_simp
  linarith

end SphereGrid
end
