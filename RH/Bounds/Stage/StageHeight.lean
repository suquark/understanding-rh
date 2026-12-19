module
public import RH.Bounds.PrimePowers.Low.Near
import all RH.Bounds.PrimePowers.Low.Near
import Mathlib.Tactic.Linarith

/-! An installed tent has two lines. Their intercepts are negatives
of each other. Store only the positive one, as a root of a rational. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
namespace ExactPrice.Temperatures

structure Height where
  k : ℕ
  rad : ℚ
  deriving Repr

structure Straight (s : Tent) : Prop where
  head : Nonempty s.I
  single : Subsingleton s.I
  side : IsEmpty s.J
  neg : ∀ i, (s.head i).b = -s.row.b

structure Height.Matches (v : Height) (s : Tent) : Prop extends Straight s where
  pos : 0 < v.k
  eq : s.row.b ^ v.k = (v.rad:ℝ)

variable {s : Tent} {v : Height}

theorem Straight.positive (h : Straight s) : 0 < s.row.b := by
  obtain ⟨i⟩ := h.head
  have e := s.head_neg i
  rw [h.neg i] at e
  exact neg_neg_iff_pos.mp e

theorem Height.Matches.rad_pos (h : v.Matches s) : 0 < v.rad := by
  have p : 0 < (v.rad:ℝ) := h.eq ▸ pow_pos h.positive _
  exact_mod_cast p

theorem Straight.near {a C S : ℝ} (ha : 0 < a) (hc : a < C) (hs : 0 < S) :
    Straight (Tent.near ha hc hs) :=
  ⟨⟨()⟩,inferInstanceAs (Subsingleton Unit),inferInstanceAs (IsEmpty Empty),fun _ => rfl⟩

end ExactPrice.Temperatures
end
