module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Grid

/-! # A common finite grid for every smoothing stage -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open scoped Classical

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- One extra state represents all points outside the half-open grid.
Positive shifts keep an outside point outside. -/
abbrev Slot (ι : Type) [Fintype ι] (d : ℕ) := Option ↥(grid ι d)

def width (r b : Batch) : ℕ := (r.side + 2) * b.n

def slot (d : ℕ) (x : ι → ℕ) : Slot ι d :=
  if h : x ∈ grid ι d then some ⟨x,h⟩ else none

def shiftSlot (z : ι → ℕ) : Slot ι d → Slot ι d
  | none => none
  | some x => slot d (x.val + z)

@[simp] lemma shiftSlot_slot (d : ℕ) (x z : ι → ℕ) :
    shiftSlot z (slot d x) = slot d (x+z) := by
  by_cases h : x ∈ grid ι d
  · rw [slot, dite_eq_left h]
    rfl
  · have he : x + z ∉ grid ι d := fun h' => h (mem_grid.mpr fun i =>
      (Nat.le_add_right ..).trans_lt (mem_grid.mp h' i))
    rw [slot, dite_eq_right h, slot, dite_eq_right he]
    rfl

def lowSlot (r b : Batch) : Slot ι (width r b) → Hidden ι r b
  | none => boxZero
  | some x => clip (N r b) x.val

def highSlot (r b : Batch) : Slot ι (width r b) → Boundary ι r
  | none => .inl boxZero
  | some x => anchor r (cell b.n x.val)

@[simp] lemma lowSlot_slot (r b : Batch) (x : ι → ℕ) :
    lowSlot r b (slot (width r b) x) = clip (N r b) x := by
  by_cases h : x ∈ grid ι (width r b)
  · rw [slot, dite_eq_left h]
    rfl
  · have hd : N r b < width r b := Nat.mul_lt_mul_of_pos_right
      (show r.side < r.side + 2 by omega) b.pos
    have he : x ∉ box ι (N r b) := fun h' => h (mem_grid.mpr fun i =>
      (mem_box.mp h' i).trans_lt hd)
    rw [slot, dite_eq_right h, clip, dite_eq_right he]
    rfl

@[simp] lemma highSlot_slot (r b : Batch) (x : ι → ℕ) :
    highSlot r b (slot (width r b) x) = anchor r (cell b.n x) := by
  by_cases h : x ∈ grid ι (width r b)
  · rw [slot, dite_eq_left h]
    rfl
  · have he : cell b.n x ∉ box ι (r.side+1) := by
      intro h'
      apply h
      apply mem_grid.mpr
      intro i
      exact (Nat.div_lt_iff_lt_mul b.pos).mp (Nat.lt_succ_of_le (mem_box.mp h' i))
    rw [slot, dite_eq_right h, anchor, clip, dite_eq_right he]
    rfl

lemma card_slot (ι : Type) [Fintype ι] (d : ℕ) :
    Nat.card (Slot ι d) = d ^ Fintype.card ι + 1 := by
  simp [Slot, Nat.card_eq_fintype_card, card_grid]

end OAI.NumberTheory.Transcendence.Schanuel.Cube
