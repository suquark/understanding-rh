module
public import RH.Bounds.PrimePowers.High.NumericHistory
import Mathlib.Tactic.Linarith

/-! A rational scale bound for all three lists. No root evaluations,
real logarithms or equality tests on real centers are needed. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation High
open Real
namespace ExactPrice.Offset.SlopeStep
open High.History

def envelope : List ℚ → ℚ
  | [] => 1
  | y :: ys => max y (max y⁻¹ (envelope ys))

def entries (b : Book) : List ℚ := b.initial.values ++ b.middle.values ++ b.last.values

def cap (b : Book) := envelope (entries b)

lemma one_le (l : List ℚ) : 1 ≤ envelope l := by
  induction l with
  | nil => exact le_rfl
  | cons y l ih => exact le_max_of_le_right (le_max_of_le_right ih)

lemma included {l : List ℚ} {y : ℚ} (h : y ∈ l) : y ≤ envelope l ∧ y⁻¹ ≤ envelope l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨le_max_left ..,le_max_of_le_right (le_max_left ..)⟩
    · have t : envelope l ≤ envelope (a::l) :=
        le_max_of_le_right (le_max_right ..)
      exact ⟨(ih m).1.trans t,(ih m).2.trans t⟩

lemma cap_pos (b : Book) : 1 ≤ (cap b:ℝ) := by exact_mod_cast one_le (entries b)

lemma power_control {x B : ℝ} {k : ℕ} (hk : 0 < k) (hx : 0 < x) (one : 1 ≤ B)
    (h : x^k ≤ B) : x ≤ B := by
  rcases k with _|k
  · cases hk
  rcases le_total x 1 with lo|hi
  · exact lo.trans one
  · rw [pow_succ] at h
    exact (le_mul_of_one_le_left hx.le (one_le_pow₀ hi)).trans h

lemma in_block {l : Roots} {b : High.Batch} {u : High.Stage}
    (h : l.positive) (m : b ∈ l.block u) :
    ∃ k : ℕ, 0 < k ∧ ∃ y ∈ l.values, b.scale ^ k = (y:ℝ) := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact ⟨l.k,h.1,y,hy,center_pow h.1 (h.2 y hy)⟩

lemma exponent {t : Book} {b : High.Batch} (h : t.good) (m : b ∈ t.hist.flatten) :
    ∃ k : ℕ, 0 < k ∧ ∃ y ∈ entries t, b.scale ^ k = (y:ℝ) := by
  rw [Book.hist,List.flatten_append,List.flatten_append,Roots.later_flat,Roots.later_flat,
    List.flatten_singleton] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨k,hk,y,hy,e⟩ := in_block h.2.2 m
    exact ⟨k,hk,y,List.mem_append_right _ hy,e⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨k,hk,y,hy,e⟩ := in_block h.2.1 m
    exact ⟨k,hk,y,List.mem_append_left _ (List.mem_append_right _ hy),e⟩
  obtain ⟨k,hk,y,hy,e⟩ := in_block h.1 m
  exact ⟨k,hk,y,List.mem_append_left _ (List.mem_append_left _ hy),e⟩

lemma scale_control {t : Book} {b : High.Batch} (h : t.good) (m : b ∈ t.hist.flatten) :
    b.scale ≤ (cap t:ℝ) ∧ b.scale⁻¹ ≤ (cap t:ℝ) := by
  obtain ⟨k,hk,y,hy,e⟩ := exponent h m
  obtain ⟨lo,hi⟩ := included hy
  constructor
  · apply power_control hk b.scale_pos (cap_pos t)
    rw [e]
    exact_mod_cast lo
  · apply power_control hk (inv_pos.mpr b.scale_pos) (cap_pos t)
    rw [inv_pow,e]
    exact_mod_cast hi

end ExactPrice.Offset.SlopeStep
end
