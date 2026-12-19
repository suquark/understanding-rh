import RH.Tensor.Layout.Geometry
import RH.Geometry.Reflection.Pages.Pages
import RH.Tensor.Wires.Blocks
import RH.Tensor.Cost.Labels
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open scoped Classical
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
namespace FiniteMirror
namespace SingleFlag

open Flat.Cap in
lemma width_pos (A : Finset Plane) : 0 ≤ Flat.width A := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [empty_width,le_refl]
  have h : Flat.width {x,x} ≤ Flat.width A := by
    apply (planar _).compare (planar _)
    intro g
    simpa [support_one] using le_support hx g
  simpa only [width_pair,dist_self] using h

/-- A lower rational estimate within one unit. The integer operation
itself does not compare any real numbers. -/
def lower (r : ℚ) : ℕ := ⌊r⌋₊
def above (r : ℚ) : ℕ := lower r + 2

def Close (x : ℝ) (r : ℚ) := (r:ℝ) < x ∧ x < r+1

lemma rounded (x : ℝ) : ∃ r : ℚ, Close x r := by
  obtain ⟨r,h,l⟩ := exists_rat_btwn (by linarith : x-1 < x)
  exact ⟨r,l,by linarith⟩

lemma room {x : ℝ} {r : ℚ} (h : Close x r) : x < (above r:ℝ) := by
  have a : (r:ℝ) < (lower r:ℝ)+1 := by
    exact_mod_cast (Nat.lt_floor_add_one r : r < (lower r:ℚ)+1)
  unfold above
  push_cast
  linarith only [a,h.2]

lemma under {x : ℝ} {r : ℚ} (h : Close x r) (hx : 0 ≤ x) : (lower r:ℝ) ≤ x := by
  by_cases z : 0 ≤ r
  · exact le_trans (by exact_mod_cast Nat.floor_le z : (lower r:ℝ) ≤ r) h.1.le
  · simpa [lower,Nat.floor_of_nonpos (le_of_not_ge z)] using hx

/-- Distinct occurrences receive distinct slots. The map to real
coordinates is only used after the table has been constructed. -/
abbrev Slot (s : Finset (Finset Plane)) := Bool ⊕ Σ A : ↥s, ↥A.val

def place (a b : Plane) (s : Finset (Finset Plane)) : Slot s → Plane
  | .inl false => a
  | .inl true => b
  | .inr j => j.2.val

end SingleFlag
end FiniteMirror
