module
public import RH.Bounds.PrimePowers.Gain.Bend
public import RH.Bounds.PrimePowers.Gain.Window
public import RH.Bounds.PrimePowers.Sensors.ProductFormula
import all RH.Bounds.PrimePowers.Sensors.ProductFormula

/-! Change the rising lines and the row together.
The last sample is at their crossing and has the largest slope. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain
open scoped Classical
namespace RampGeo.Split

variable {b : Bend} {c : b.I} {t : Tent} {s d u ρ η : ℝ} {θ : b.I → ℝ}

def lift (b : Bend) (θ : b.I → ℝ) (l : Line) (i : b.I) : Line :=
  ⟨l.a + b.slope i, l.b + (b.intercept i + θ i)⟩

lemma lift_apply (l : Line) (i : b.I) (x : ℝ) :
    lift b θ l i x = l x + b.piece θ i x := by
  simp only [lift,Line.apply,Bend.piece]
  ring

structure Good (t : Tent) (b : Bend) (c : b.I) (s d u ρ η : ℝ) (θ : b.I → ℝ) : Prop where
  pos : 0 < s
  matchAt : t.f s = t.g s
  valid : b.Valid d u ρ η θ
  head : ∀ i, (t.head i).b + η ≤ 0
  back : ∀ j, (t.branch j).a + η ≤ 0
  final : ∀ i, b.slope i ≤ b.slope c
  best : ∀ i, i ≠ c → b.piece θ i s < b.piece θ c s

variable (h : Good t b c s d u ρ η θ)
namespace Good
include h in
lemma wins (i : b.I) : b.piece θ i s ≤ b.piece θ c s := by
  rcases eq_or_ne i c with eq|ne
  · exact eq ▸ le_rfl
  · exact (h.best i ne).le

include h in
lemma below (j : t.I) (i : b.I) : 0 < (lift b θ (t.head j) i).a :=
  add_pos_of_pos_of_nonneg (t.head_pos j) (h.valid.slope_mem i).1

include h in
lemma above (j : Option t.J) (i : b.I) : (lift b θ (t.branch j) i).a < 0 :=
  (add_lt_add_right (h.valid.slope_mem i).2 _).trans_le (h.back j)

include h in
lemma below_row (j : t.I) (i : b.I) :
    (lift b θ (t.head j) i).b < (lift b θ t.row c).b := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun l => t.branch l s)
  have eq : t.f s = t.branch k s := h.matchAt.trans hk
  have left : (lift b θ (t.head j) i).b < lift b θ (t.head j) i s := by
    rw [Line.apply]
    exact lt_add_of_pos_left _ (mul_pos (h.below j i) h.pos)
  have right : lift b θ (t.branch k) c s < (lift b θ (t.branch k) c).b := by
    rw [Line.apply]
    exact add_lt_of_neg_left _ (mul_neg_of_neg_of_pos (h.above k c) h.pos)
  apply left.trans_le
  apply le_trans _ (le_trans right.le ?_)
  · rw [lift_apply,lift_apply,←eq]
    exact add_le_add (t.head_le s j) (h.wins i)
  · apply add_le_add_left
    cases k with
    | none => exact le_rfl
    | some l => exact (t.side_lt l).le

include h in
lemma left (i : b.I) (hi : b.slope i ≤ b.slope c) {x} (hx : s ≤ x) :
    b.piece θ i x ≤ b.piece θ c x := by
  have le := h.wins i
  unfold Bend.piece at *
  linarith only [le,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hx)]

def tent (h : Good t b c s d u ρ η θ) : Tent where
  I := t.I × b.I
  J := t.J
  head j := lift b θ (t.head j.1) j.2
  row := lift b θ t.row c
  side j := lift b θ (t.side j) c
  head_pos j := h.below j.1 j.2
  row_neg := h.above none c
  side_neg j := h.above (some j) c
  head_neg j := (add_lt_add_right (h.valid.intercept_mem j.2).2 _).trans_le (h.head j.1)
  head_lt j := h.below_row j.1 j.2
  side_lt j := add_lt_add_left (t.side_lt j) _

end Good
end RampGeo.Split
end
