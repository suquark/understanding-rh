module
public import RH.Supplement.PrimeOrder.OrderedPlan
import all RH.Prices.Places.Sensors.SectorRoster
import all RH.Prices.Places.Slopes.OffsetModel
import all RH.Prices.Places.Slopes.OffsetGain
import all RH.Bounds.PrimePowers.Schedule.SectorBends
import all RH.Bounds.PrimePowers.Sector.SectorNumbered
import all RH.Bounds.PrimePowers.Gain.Global

/-! The price corrections only change the intercept of each real
branch. Erasing those intercepts gives exactly the same list as the
integer construction, including its order. -/
section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Gain
open High.History NumberField ExactPrice.FiniteSlopes ExactPrice.Temperatures
namespace ExactPrice.Offset.Roster

variable {F : Type} {T : Sensors (𝓞 ℚ) F}
    {peak goal : ℝ} {d u : T.I → ℝ} (D : Finset Nat.Primes)
    (hp : 0 < peak) (hg : 0 < goal) (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (table : ∀ j, Gain.Table (d j) (u j)) (usable : ∀ j, Gain.Certified (fun p => p ∈ D) goal (table j))
    {book : Book} (fit : ∀ j, SlopeStep.calibrated book (T.tent j) (d j) (u j) peak (table j).δ)
    (a : Roster T)

theorem fold_mpr {t s : Tent} (e : t = s) (a : Slopes s)
    (b : BranchOrder s) (h : Height) :
    armOf ((congrArg Slopes e).mpr a) ((congrArg BranchOrder e).mpr b) h = armOf a b h := by
  cases e
  rfl

set_option maxHeartbeats 550000 in
theorem project_table (θ : D → ℝ) (H : T.I → Height) :
    FiniteSlopes.project (fromTable D hp hg window table usable fit a θ) H =
      expand (FiniteSlopes.project a H) book (fun j => (table j).N) := by
  unfold FiniteSlopes.project expand
  congr 1
  funext i
  dsimp only [headOrder,fromTable,SlopeStep.modelSlopes,BranchOrder.grid,SlopeStep.gridSlopes]
  refine (fold_mpr ?_ _ _ _).trans ?_
  · simp only [modelOn,grid_perturb,SlopeStep.unpair]
    rfl
  · unfold armOf Serial.bend
    congr 1
    funext j
    rcases j with ⟨⟨_|k,i⟩,x⟩ <;> rfl

theorem projected (θ : D → ℝ) (y : T.I → ℝ)
    (H : T.I → Height) {N : ℕ} (level : ∀ j, (table j).N = N) :
    FiniteSlopes.project ((fromTable D hp hg window table usable fit a θ).lower y) H =
      expandAt (FiniteSlopes.project a H) book N := by
  change FiniteSlopes.project (fromTable D hp hg window table usable fit a θ) H = _
  rw [project_table,expandAt]
  exact congrArg _ (funext level)

end ExactPrice.Offset.Roster
end
