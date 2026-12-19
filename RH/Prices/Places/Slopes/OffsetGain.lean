module
public import RH.Prices.Places.Slopes.OffsetMargins
import Mathlib.Tactic.FieldSimp

/-! Compute the rational slopes before choosing vertical shifts.
The order of the grid gives the multiplier directly. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High
open Real
namespace ExactPrice.Offset.SlopeStep
open High.History

variable {N : ℕ} {t : Tent} {d u peak ρ ε : ℝ}

def rise (book : Book) (N : ℕ) : ℚ :=
  1 / (14400 * ((N:ℚ)+3) * cap book ^ 3)

def rowSlope (book : Book) (i : Fin (N+2)) : ℚ :=
  rise book N * ((i.val:ℚ)+1)

theorem rise_eq (N : ℕ) {book : Book} (h : calibrated book t d u peak ε) :
    (rise book N : ℝ) = Bend.rate N u (height t d u peak (ε/2)) := by
  have pos : 0 < (cap book:ℝ) := zero_lt_one.trans_le (cap_pos book)
  have hu := h.1
  rw [rise,Bend.rate,h.2,halfMargin]
  push_cast
  field_simp
  ring

lemma rowSlope_eq {book : Book} (h : calibrated book t d u peak ε) (i : Fin (N+2)) :
    (rowSlope book i:ℝ) = (Bend.grid N d u (height t d u peak (ε/2))).slope i := by
  rw [rowSlope,Rat.cast_mul,rise_eq N h,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  rfl

lemma unpair {a b : Prop} {γ : Sort*} (k : a → b → γ) (x : a ∧ b) :
    And.rec (motive:=fun _ => γ) k x = k x.1 x.2 := by cases x; rfl

set_option maxHeartbeats 450000 in
noncomputable def gridSlopes (hp : 0 < peak) (hρ : 0 < ρ) (hε : 0 < ε)
    (h : t.Window d u peak) (fine : (u-d)/(N+1:ℝ) < d*ρ/2)
    {book : Book} (fit : calibrated book t d u peak ε) (v : Offset.Slopes t)
    (θ : Fin (N+2) → ℝ) :
    Offset.Slopes ((grid_perturb (N:=N) hp hρ (half_pos hε) h fine).tent θ) := by
  simp only [grid_perturb,unpair]
  exact lift (b:=Bend.grid N d u (height t d u peak (ε/2))) _ _ _ v
    (rowSlope (N:=N) book) (rowSlope_eq (N:=N) fit)

end ExactPrice.Offset.SlopeStep
end
