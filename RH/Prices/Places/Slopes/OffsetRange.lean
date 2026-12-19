module
public import RH.Prices.Places.Slopes.OffsetStride
public import RH.Prices.Places.Profiles.OffsetLineage
public import RH.Bounds.PrimePowers.Gain.Global
import all RH.Bounds.PrimePowers.Gain.Global

/-! A common positive radius for every model with the same table
length and the same bounds on its windows. -/
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High
open Real
namespace ExactPrice.Offset.SlopeStep
open High.History
open scoped Classical

set_option maxHeartbeats 700000 in
lemma model_radius {R L : Type} {T : Sensors R L}
    {peak goal : ℝ} {d u : T.I → ℝ} (D : Finset Nat.Primes)
    (hp : 0 < peak) (hg : 0 < goal) (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (table : ∀ j, Gain.Table (d j) (u j)) (usable : ∀ j, Gain.Certified (fun p => p ∈ D) goal (table j))
    {book : Book} (fit : ∀ j, calibrated book (T.tent j) (d j) (u j) peak (table j).δ)
    {A N : ℕ} (level : ∀ j, (table j).N = N)
    (gaps : ∀ j, (drift book A N:ℝ) ≤ d j ∧
      (drift book A N:ℝ) ≤ (u j-d j) / (N+1:ℝ)) :
    let f := modelOn hp hg window table D (fun j => (usable j).1) (fun j => (usable j).2) (allowed := (fun p => p ∈ D)) (fun _ hp => hp)
    (reserve book A N:ℝ) ≤ f.radius := by
  intro f
  simp only [f,modelOn]
  rw [le_div_iff₀' (by norm_num : 0 < (2:ℝ))]
  apply Finset.le_inf'
  rintro (_|j) _
  · exact reserve_le book A N
  · simp only [Option.elim,grid_perturb,unpair]
    have hj := gaps j
    rw [← level j] at hj ⊢
    exact room_ok (fit j) hj.1 hj.2

end ExactPrice.Offset.SlopeStep
end
