module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.Algebra.Group.Submonoid.BigOperators

public import RH.Digits.Corrections.Window.Cancellation

/-!
# Path credits for window coefficients

A path grading (`Pot`) on matrices induces a grading on series. If each color's matrix
has the appropriate grade, all factors and windows are graded. Windows further enjoy
a special credit gain: to get credit from one slot it is enough to use only the blocks
of displacement `≥ a` (or alternatively only those of displacement `< b`).

Replace a low slot by a middle slot. The difference has full credit, using
the right insertion on the lower piece and the left insertion on the upper piece.
Only the middle piece is included in the alphabet.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

/-- An executable table of slot multisets. Row j ≤ n has replaced j of
the selected n copies. A row is specified solely by its integer counts. -/
def row {α : Type*} (low mid : α) (n j : ℕ) (rest : Multiset α) : Multiset α :=
  Multiset.replicate (n-j) low + (Multiset.replicate j mid + rest)

/-- Remove exactly m occurrences, without finding an unspecified complement. -/
def restAfter {α : Type*} [DecidableEq α] (low : α) (m : ℕ)
    (s : Multiset α) : Multiset α := s - Multiset.replicate m low

noncomputable section

/-- A finite identity over any ring. Its coefficients need no grading,
commutation, or order tests. Each summand uses the row for n−1 slots. -/
theorem row_sum {α R : Type*} [Ring R] (W : Series α R) (low mid : α)
    (n : ℕ) (s : Multiset α) :
    coeff (Multiset.replicate n low + s) W =
      (∑ j ∈ Finset.range n, coeff (row low mid (n-1) j s) (D low W - D mid W))
      + coeff (Multiset.replicate n mid + s) W := by
  let f (j : ℕ) := coeff (row low mid n j s) W
  have step (j : ℕ) (hj : j ∈ Finset.range n) :
      coeff (row low mid (n-1) j s) (D low W - D mid W) = f j - f (j+1) := by
    rw [map_sub, coeff_D, coeff_D]
    have hh := Finset.mem_range.mp hj
    unfold f row
    rw [show n-j = n-1-j+1 by omega, show n-(j+1) = n-1-j by omega,
      Multiset.replicate_succ, Multiset.replicate_succ, Multiset.cons_add,
      Multiset.cons_add, Multiset.add_cons]
  rw [Finset.sum_congr rfl step, Finset.sum_range_sub']
  simp [f,row]

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ)

section

variable {T : α → Matrix C C R}

/-! ## Changing alphabet -/

section

variable {β : Type*} (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α)

theorem pull_cut (side : Side) (n : ℕ) (f : Ser) :
    pull σ (cut side t u n f) = cut side t u n (pull σ f) := by
  ext; simp [coeff_cut, coeff_pull]

include hc

theorem pull_iterate (n : ℕ) :
    pull σ (iterate t u T n).1 = (iterate t u (T ∘ σ) n).1 ∧
    pull σ (iterate t u T n).2 = (iterate t u (T ∘ σ) n).2 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, pull_mul, pull_cut, pull_expo hc, ih]

theorem pull_fast : pull σ (fast t u T) = fast t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, fast, ← (pull_iterate t u hc σ s.card).1]

theorem pull_slow : pull σ (slow t u T) = slow t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, slow, ← (pull_iterate t u hc σ s.card).2]

theorem pull_window : pull σ (window t a b T) = window t a b (T ∘ σ) := by
  simp [window, pull_mul, pull_fast t a hc, pull_slow t b hc, pull_expo hc]

end

/-! ## Path credits -/

/-- The grading from a `Pot`, reindexed. -/
def pathGrade (p : Pot C R) (d : ℕ × ℕ) : AddSubgroup Mat := p.grade d.1 d.2

instance (p : Pot C R) : SetLike.GradedMonoid (pathGrade p) where
  one_mem := p.one_mem
  mul_mem := fun _ _ => p.mul_mem

/-- Series graded according to the score `c` for the slots
(and number of slots for the degree). -/
abbrev Scored (p : Pot C R) (c : Multiset α →+ ℕ) (d : ℕ × ℕ) (f : Ser) : Prop :=
  Graded (pathGrade p) (Multiset.cardHom.prod c) d f

variable {p : Pot C R} {c : Multiset α →+ ℕ}

theorem scored_expo (h : ∀ x, T x ∈ p.grade 1 (c {x})) : Scored p c 0 (expo T) := by
  apply graded_expo
  intro x
  change T x ∈ p.grade (Multiset.card {x}) _
  rw [Multiset.card_singleton]
  exact h x

theorem scored_cut {f : Ser} {d : ℕ × ℕ} {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ}
    (hf : Scored p c d f) : Scored p c d (cut side t u n f) :=
  fun s => p.mask_mem _ (hf s)

variable (he : Scored p c 0 (expo T))
include he

private theorem scored_iterate (n : ℕ) :
    Scored p c 0 (iterate t u T n).1 ∧ Scored p c 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    have h := ((ih.1.mul_left he).mul_left ih.2).sub graded_one
    exact ⟨(graded_one.sub (scored_cut h)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (scored_cut h))⟩

theorem scored_fast : Scored p c 0 (fast t u T) :=
  fun s => (scored_iterate t u he s.card).1 s

theorem scored_slow : Scored p c 0 (slow t u T) :=
  fun s => (scored_iterate t u he s.card).2 s

theorem scored_fastFactor : Scored p c 0 (fastFactor t u T) :=
  he.mul_left (scored_slow t u he)

theorem scored_slowFactor : Scored p c 0 (slowFactor t u T) :=
  (scored_fast t u he).mul_left he

theorem scored_window : Scored p c 0 (window t a b T) :=
  (scored_slowFactor t a he).mul_left (scored_slow t b he)

/-- The two expressions for one marked letter. Neither definition requires
the marked letter to commute with any other letter. -/
def rightMark (T : α → Mat) (L : Mat) : Ser :=
    window t a b T * X t b T L - X t a T L * window t a b T

def leftMark (T : α → Mat) (L : Mat) : Ser :=
    Y t a T L * window t a b T - window t a b T * Y t b T L

omit he in
theorem equal_marks (T : α → Mat) (L : Mat) (hc : ∀ y, Commute L (T y)) :
    rightMark t a b T L = leftMark t a b T L := by
  have comm : const L * expo T = expo T * const L := by
    ext s : 1
    rw [coeff_const_mul,coeff_mul_const,coeff_expo]
    have h (l : List α) : Commute L (l.map T).prod := by
      induction l with
      | nil => exact Commute.one_right _
      | cons y l ih => exact (hc y).mul_right ih
    exact (h _).eq
  have sum (v : ℝ) : X t v T L + Y t v T L =
      fast t v T * const L * fastFactor t v T := by
    rw [X_apply,Y_apply,slowFactor,fastFactor,mul_assoc (fast t v T),← comm,
      ← mul_assoc (fast t v T),mul_assoc (fast t v T * const L),cut_fast_add_slow]
  have e : window t a b T * (X t b T L + Y t b T L) =
      (X t a T L + Y t a T L) * window t a b T := by
    rw [sum,sum,← mul_assoc,← mul_assoc,window_mul_fast,mul_assoc _ _ (window t a b T),
      fastFactor_mul_window]
  rw [mul_add,add_mul] at e
  rw [rightMark,leftMark,sub_eq_sub_iff_add_eq_add]
  exact e.trans (add_comm ..)

variable {a b} (hab : a ≤ b) {m : ℕ}
include hab

/-- Only the two masked side matrices need a grade. -/
theorem scored_right (L : Mat)
    (h : mask (fun i j => a ≤ t i - t j) L ∈ p.grade 1 m) :
    Scored p c (1, m) (rightMark t a b T L) := by
  have hw := scored_window t a b he
  have hX {u : ℝ} (hu : a ≤ u) : Scored p c (1, m) (X t u T L) := by
    rw [← X_mask t T hu, X_apply]
    exact scored_cut (((scored_slowFactor t u he).mul_left (graded_const h)).mul_right
      (scored_slow t u he))
  exact (hw.mul_left (hX hab)).sub ((hX le_rfl).mul_right hw)

theorem scored_left (L : Mat)
    (h : mask (fun i j => t i - t j < b) L ∈ p.grade 1 m) :
    Scored p c (1, m) (leftMark t a b T L) := by
  have hw := scored_window t a b he
  have hY {u : ℝ} (hu : u ≤ b) : Scored p c (1, m) (Y t u T L) := by
    rw [← Y_mask t T hu, Y_apply]
    exact scored_cut (((scored_fast t u he).mul_left (graded_const h)).mul_right
      (scored_fastFactor t u he))
  exact ((hY hab).mul_right hw).sub (hw.mul_left (hY le_rfl))

variable (hc : ∀ x y, Commute (T x) (T y))
include hc

theorem scored_difference {low mid : α} {lo hi : Mat}
    (split : lo + T mid + hi = T low) (hcomm : ∀ x, Commute hi (T x))
    (hlo : mask (fun i j => a ≤ t i - t j) lo ∈ p.grade 1 m)
    (hhi : mask (fun i j => t i - t j < b) hi ∈ p.grade 1 m) :
    Scored p c (1, m) (D low (window t a b T) - D mid (window t a b T)) := by
  have e : D low (window t a b T) - D mid (window t a b T) =
      rightMark t a b T lo + leftMark t a b T hi := by
    rw [← equal_marks t a b T hi hcomm,D_window_fast t a b hc,D_window_fast t a b hc,
      ← split,rightMark,rightMark]
    simp only [map_add,add_mul,mul_add]
    rw [add_sub_add_comm, add_sub_add_comm,add_right_comm,add_sub_cancel_right]
  rw [e]
  intro s
  rw [map_add]
  exact add_mem (scored_right t he hab lo hlo s) (scored_left t he hab hi hhi s)

omit hc hab in
theorem telescope {low mid : α}
    (gap : Scored p c (1, m) (D low (window t a b T) - D mid (window t a b T)))
    (hmid : c {mid} = 1) (n : ℕ) (s : Multiset α) (hs : m ≤ n + c s) :
    coeff (Multiset.replicate n low + s) (window t a b T) ∈ p.grade (n + s.card) m := by
  rw [row_sum _ low mid]
  refine add_mem (sum_mem (fun j hj => ?_)) ?_
  · have hj' := Finset.mem_range.mp hj
    refine p.mono ?_ (Nat.le_add_left _ _) (gap (row low mid (n-1) j s))
    change (row low mid (n-1) j s).card + 1 ≤ n + s.card
    simp only [row, Multiset.card_add, Multiset.card_replicate]
    omega
  · have hmid' (r : ℕ) : c (Multiset.replicate r mid) = r := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Multiset.replicate_succ, ← Multiset.singleton_add, map_add, hmid, ih, Nat.add_comm]
    refine p.mono ?_ ?_ (scored_window t a b he (Multiset.replicate n mid + s))
    · simp
    · change m ≤ c (Multiset.replicate n mid + s) + 0
      simpa only [map_add, hmid', add_zero] using hs

end

/-! ## Application in a window test -/

variable {t a b} {p : Pot C R} {B m : ℕ} {T : Letter B → Matrix C C R}

/-- The sides never enter the alphabet. Only the middle letter can be repeated.
The two side matrices themselves do not need grades. -/
theorem replace_middle {chunk : Fin B} {mid lo hi : Mat}
    (hab : a ≤ b) (split : lo + mid + hi = T (.low chunk))
    (letter_mem : ∀ x, T x ∈ p.grade 1 0)
    (middle_mem : mid ∈ p.grade 1 1)
    (hlo : mask (fun i j => a ≤ t i - t j) lo ∈ p.grade 1 m)
    (hhi : mask (fun i j => t i - t j < b) hi ∈ p.grade 1 m)
    (hc : ∀ i j, Commute (T i) (T j))
    (hm : ∀ i, Commute mid (T i)) (hh : ∀ i, Commute hi (T i))
    (hhm : Commute hi mid)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m := by
  let σ : Letter B → Option (Letter B) := some
  let U : Option (Letter B) → Mat := fun x => x.elim mid T
  have hu (x y) : Commute (U x) (U y) := by
    cases x <;> cases y
    · exact Commute.refl _
    · exact hm _
    · exact (hm _).symm
    · exact hc _ _
  have hiu (x) : Commute hi (U x) := by
    cases x
    · exact hhm
    · exact hh _
  let c : Multiset (Option (Letter B)) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp
      (Multiset.mapAddMonoidHom (fun x => x.elim 1 (fun _ => 0)))
  have he : Scored p c 0 (expo U) := by
    apply scored_expo
    rintro (_ | x)
    · simpa [c,U] using middle_mem
    · simpa [c,U] using letter_mem x
  have g := scored_difference t he hab hu (low := σ (.low chunk)) (mid := none)
    split hiu hlo hhi
  change coeff s (window t a b (U ∘ σ)) ∈ _
  let r := restAfter (.low chunk) m s
  have hr : s = Multiset.replicate m (.low chunk) + r :=
    (add_comm _ r).trans (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hs)) |>.symm
  rw [hr]
  rw [← pull_window t a b hu, coeff_pull, Multiset.map_add,
      Multiset.map_replicate, Multiset.card_add, Multiset.card_replicate,
      ← Multiset.card_map σ r]
  exact telescope t he g (by simp [c]) m _ (Nat.le_add_right ..)

variable (test : WindowTest t a b m T p)

theorem full_credit (hab : a ≤ b)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low test.chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m :=
  replace_middle hab test.split test.letter_mem test.mid_mem test.lo_mask_mem test.hi_mask_mem
    test.commute test.mid_comm test.hi_comm test.hi_mid hs

include test in
theorem test_scored : Scored p 0 0 (expo T) :=
  scored_expo test.letter_mem

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
