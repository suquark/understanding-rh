module
public import RH.Digits.Corrections.Evaluate.ClockJob
public import RH.Digits.Recovery.Splitting.SplitOrdered

/-! The correction formula is a single choice per scale. Neither the
packet nor the coordinate nor the bit enters its time function. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan Fan.IntegerPad Geometry DigitLabels

theorem tick_bounds (p : Params) (i : Bin (4000*p.k)) :
    L p ≤ (tick p.q p.k i:ℝ) ∧ (tick p.q p.k i:ℝ) ≤ H p := by
  have h : L p ≤ H p := by linarith only [rates p]
  cases i with
  | mid i =>
    dsimp only [tick]
    rw [Rat.cast_add,Rat.cast_mul,Angles.first_ok,Angles.step_ok,Rat.cast_natCast]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity)
      (by linarith only [rates p])),?_⟩
    exact (mesh_mono p (show i.val - 2 ≤ 4000*p.k by omega)).trans_eq (mesh_end p)
  | back | low => rw [tick,Angles.first_ok]; exact ⟨le_rfl,h⟩
  | high =>
    have hh : (tick p.q p.k .high:ℝ) = H p := by simp [tick,H,ρ]
    rw [hh]
    exact ⟨h,le_rfl⟩

def ensemble (q n : ℕ) {B k : ℕ} {W I : Type}
    (packets : Labels W) (bits : Labels I) (axes : W → Angles) (e : Tree B k) :
    Pass ((W × Fin n × I) → (Letter B → ℤ) × ℤ) ((W × Fin n × I) → ℤ) :=
  Pass.ordered (packets.pair ((Labels.fin n).pair bits)) (fun v => compute q (axes v.1) e)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
