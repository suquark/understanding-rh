module
public import RH.Certificates.Elimination.LogNames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import RH.Prices.Places.Correction.CashVariation
import Mathlib.Tactic.Ring

/-! A common tolerance for one backward substitution. If every surviving
coordinate and the slack changed by at most t, the projected endpoints
move by at most the sum of the absolute coefficients times t. -/
@[expose] public section
namespace ExactPrice.Correction
variable {X : Type*}

def cost (a : Cut X) := weight a.f + |a.slack|

theorem cost_nn (a : Cut X) : 0 ≤ cost a := add_nonneg (weight_nn _) (abs_nonneg _)

def budget (l : List (Cut X)) : ℚ := 1 + (l.map cost).sum

theorem budget_one (l : List (Cut X)) : 1 ≤ budget l := by
  refine le_add_of_nonneg_right (List.sum_nonneg ?_)
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact cost_nn a

theorem cost_le {l : List (Cut X)} {a : Cut X} (ha : a ∈ l) :
    cost a ≤ budget l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have eq : budget (b::l) = cost b + budget l := by simp [budget]; ring
    rw [eq]
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_add_of_nonneg_right (zero_le_one.trans (budget_one _))
    exact (ih h).trans (le_add_of_nonneg_left (cost_nn _))

def room (l : List (Cut X)) (e : Amount) := e.scale (budget l)⁻¹

theorem room_spec (l : List (Cut X)) {e : Amount} (pos : 0 < e.val) :
    0 < (room l e).val ∧ (room l e).val ≤ e.val ∧
    (budget l:ℝ) * (room l e).val = e.val := by
  have one : (1:ℝ) ≤ budget l := by exact_mod_cast budget_one l
  have h := zero_lt_one.trans_le one
  rw [room,Amount.val_scale,Rat.cast_inv]
  exact ⟨mul_pos (inv_pos.mpr h) pos,
    mul_le_of_le_one_left pos.le (inv_le_one_of_one_le₀ one),mul_inv_cancel_left₀ h.ne' _⟩

theorem endpoint {l : List (Cut X)} {a : Cut X} (ha : a ∈ l)
    {u v : X → ℝ} {δ : ℝ} {e : Amount} (he : 0 < e.val)
    (hd : 0 ≤ δ) (le : δ ≤ (room l e).val)
    (near : ∀ j, |v j-u j| ≤ (room l e).val) :
    |a.score v 0 - a.score u δ| ≤ e.val := by
  have t := room_spec l he
  rw [Cut.score,Cut.score,mul_zero,sub_zero,sub_sub_eq_add_sub,add_sub_right_comm]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg hd]
  refine (add_le_add (movement a.f near) (mul_le_mul_of_nonneg_left le (abs_nonneg _))).trans ?_
  rw [← add_mul,← Rat.cast_abs,← Rat.cast_add]
  exact (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (cost_le ha)) t.1.le).trans_eq t.2.2

end ExactPrice.Correction
end
