module
public import RH.Prices.Places.Joint.AllGround
public import RH.Certificates.Unified.RationalMove
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! At a sufficiently divisible mesh each rational entry is fixed. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor
open Certified Certified.Watch OneTarget
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Named.Joint
open Envelope.Unified

theorem rational_site (x : Watch.Grid) (r : ℕ) (h : ∀ i, (x i).den ∣ r+1) :
    stepTo r (Survey.site x) = Survey.site x := by
  ext i
  obtain ⟨m,hm⟩ := h i
  have den : (r:ℝ)+1 = (↑(x i).den:ℝ)*m := by exact_mod_cast hm
  have num : (x i:ℝ) * ((r:ℝ)+1) = (((x i).num*(m:ℤ):ℤ):ℝ) := by
    have pos : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
    have e := ((div_eq_iff pos).mp (Rat.num_div_den (x i))).symm
    have f : (x i:ℝ) * (↑(x i).den:ℝ) = ((x i).num:ℝ) := by exact_mod_cast e
    rw [den,←mul_assoc,f]
    push_cast
    rfl
  change ((mesh r (Survey.site x) i:ℚ):ℝ) = (x i:ℝ)
  change ((↑(round ((x i:ℝ) * (r+1:ℝ))) / (r+1:ℚ) : ℚ) : ℝ) = (x i:ℝ)
  rw [num,round_intCast]
  push_cast
  rw [div_eq_iff (by positivity),num]
  push_cast
  rfl

/-- A common depth for both coordinates. Each denominator is positive. -/
def coordinateLevel (x : Grid) := max (x 0).den (x 1).den

theorem retained {x : Grid} {d : ℕ} (h : coordinateLevel x ≤ d+1) :
    stepTo (period d) (Survey.site x) = Survey.site x := by
  apply rational_site
  intro i
  apply absorbs (x i).den_pos
  refine le_trans ?_ h
  fin_cases i
  · exact le_max_left ..
  · exact le_max_right ..

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Named.Joint
end
