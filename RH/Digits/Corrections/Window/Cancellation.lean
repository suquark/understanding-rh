module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Window.Slope

/-!
# Window cancellation

The cancellation theorem for a speed window, in an explicit form used to build a formula.

Write U,V for the inverse factors, F = E V, S = U E. Differentiating U E V = 1 gives

  U E' V = -(U' F) - S V'.

The two summands have fast and slow slope support respectively, **counting** the extra slot.
Thus `X := F⁻¹ F'` is the fast projection of `S L S⁻¹`. The slow blocks of `L` make no
contribution because both `S` and `S⁻¹` have slow slope support. Now differentiate
`W U_b = U_a`, where `W` is the window on `[a,b)`:

```
  W' = W X_b - X_a W.
```

This expresses `W'` just using the blocks of `L` of displacement `≥ a`.
An analogous formula just uses the blocks of displacement `< b`.

This simplification of the cancellation argument has a further payoff. Since the fast
formula is *explicit* in the projected matrix of the marked slot, we can construct the
correction circuit already syntactically suitable for peeling; no need for a separate
cancellation argument there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ) (T : α → Matrix C C R)

theorem window_eq_fast :
    window t a b T = fast t a T * fastFactor t b T := mul_assoc ..

theorem fastFactor_mul_window :
    fastFactor t a T * window t a b T = fastFactor t b T := by
  rw [window_eq_fast, ← mul_assoc, fastFactor_mul_fast, one_mul]

theorem window_mul_fast :
    window t a b T * fast t b T = fast t a T := by
  rw [window_eq_fast, mul_assoc, fastFactor_mul_fast, mul_one]

/-- Fast projection term for slot insertion (also called `mark`). -/
def X : Mat →+ Ser where
  toFun L := cut .fast t u 1 (slowFactor t u T * const L * slow t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

/-- Slow projection term for slot insertion. -/
def Y : Mat →+ Ser where
  toFun L := cut .slow t u 1 (fast t u T * const L * fastFactor t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

theorem X_apply (L : Mat) :
    X t u T L = cut .fast t u 1 (slowFactor t u T * const L * slow t u T) := rfl

theorem Y_apply (L : Mat) :
    Y t u T L = cut .slow t u 1 (fast t u T * const L * fastFactor t u T) := rfl

variable {u a b}

theorem X_mask (h : a ≤ u) (L : Mat) :
    X t u T (mask (fun i j => a ≤ t i - t j) L) = X t u T L := by
  rw [← sub_eq_zero, ← map_sub, X_apply]
  refine OnSide.cut_fast (((onSide_slowFactor t u T).mul_left (graded_const ?_)).mul_right
    (onSide_slow t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using (lt_of_not_ge hn).trans_le h

theorem Y_mask (h : u ≤ b) (L : Mat) :
    Y t u T (mask (fun i j => t i - t j < b) L) = Y t u T L := by
  rw [← sub_eq_zero, ← map_sub, Y_apply]
  refine OnSide.cut_slow (((onSide_fast t u T).mul_left (graded_const ?_)).mul_right
    (onSide_fastFactor t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using h.trans (le_of_not_gt hn)

variable (u a b) {T}
variable (hc : ∀ x y, Commute (T x) (T y)) (x : α)
include hc

/-- Differentiate the identity for the inverse factors. -/
theorem inverse_tangent :
    X t u T (T x) = -(D x (fast t u T) * fastFactor t u T) ∧
    Y t u T (T x) = -(slowFactor t u T * D x (slow t u T)) := by
  have hf : OnSide .fast t u 1 (D x (fast t u T) * fastFactor t u T) :=
    ((onSide_fast t u T).derivative x).mul_right (onSide_fastFactor t u T)
  have hs : OnSide .slow t u 1 (slowFactor t u T * D x (slow t u T)) :=
    (onSide_slowFactor t u T).mul_left ((onSide_slow t u T).derivative x)
  have h := congrArg (D x) (sandwich t u T)
  rw [D_one,D_mul,D_mul,add_mul,mul_assoc (D x _)] at h
  have e : fast t u T * D x (expo T) * slow t u T =
      -(D x (fast t u T) * fastFactor t u T) - slowFactor t u T * D x (slow t u T) := by
    rw [fastFactor, slowFactor, eq_sub_iff_add_eq,eq_neg_iff_add_eq_zero]
    rw [add_comm,← add_assoc]
    exact h
  constructor
  · rw [X_apply, slowFactor, mul_assoc (fast t u T), ← D_expo hc, e, map_sub,
      map_neg, hf.cut_eq, hs.cut_fast, sub_zero]
  · rw [Y_apply, fastFactor, ← mul_assoc, mul_assoc (fast t u T), ← D_expo' hc, e, map_sub,
      map_neg, hf.cut_slow, hs.cut_eq, neg_zero, zero_sub]

theorem D_window_fast :
    D x (window t a b T) =
      window t a b T * X t b T (T x) - X t a T (T x) * window t a b T := by
  rw [(inverse_tangent t b hc x).1, (inverse_tangent t a hc x).1, mul_neg, neg_mul,
    neg_sub_neg, mul_assoc (D x _), fastFactor_mul_window, ← mul_assoc, ← sub_mul,
    ← window_mul_fast t a b T, D_mul, add_sub_cancel_right, mul_assoc, fast_mul_fastFactor, mul_one]

/-- Inserting a slot into a window coefficient is additive in that letter matrix. -/
theorem window_multilinear (s : Multiset α) :
    ∃ h : Mat →+ Mat, ∀ x, coeff (x ::ₘ s) (window t a b T) = h (T x) := by
  let h : Mat →+ Ser :=
    { toFun := fun L => window t a b T * X t b T L - X t a T L * window t a b T
      map_zero' := by simp
      map_add' := by intro; simp [mul_add, add_mul, add_sub_add_comm] }
  exact ⟨(coeff s).comp h, fun x => congrArg (coeff s) (D_window_fast t a b hc x)⟩

variable {a b}

/-- The projection-based formula used in the correction template is correct. -/
theorem insertWindow_eq (hab : a ≤ b) :
    insertWindow t a b T x = D x (window t a b T) := by
  rw [D_window_fast t a b hc, ← X_mask t T hab, ← X_mask t T (le_refl a)]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
