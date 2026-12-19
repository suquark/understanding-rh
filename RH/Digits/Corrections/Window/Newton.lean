module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Window.Definitions
import Mathlib.Tactic.Abel

/-! # Coefficient stabilization for the two-sided correction -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {R α : Type*} [Ring R]

namespace Series

/-- Vanishing through degree `n-1`. -/
def Vanishes (n : ℕ) (f : Series α R) : Prop :=
  ∀ s : Multiset α, s.card < n → coeff s f = 0

variable {n m : ℕ} {f g : Series α R}

theorem Vanishes.mul (hf : Vanishes n f) (hg : Vanishes m g) :
    Vanishes (n + m) (f * g) := by
  intro s hs
  rw [coeff_mul]
  apply Multiset.sum_eq_zero
  intro _ hx
  obtain ⟨⟨p, q⟩, h, rfl⟩ := Multiset.mem_map.mp hx
  have hpq : p + q = s := Multiset.mem_antidiagonal.mp h
  change coeff p f * coeff q g = 0
  rw [← hpq, Multiset.card_add] at hs
  by_cases hp : p.card < n
  · rw [hf _ hp, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem vanishes_zero (f : Series α R) : Vanishes 0 f := by
  intro _ h
  exact ((Nat.not_lt_zero _) h).elim

theorem Vanishes.mul_left (hf : Vanishes n f) (g : Series α R) : Vanishes n (g * f) := by
  simpa using (vanishes_zero g).mul hf

theorem Vanishes.mul_right (hf : Vanishes n f) (g : Series α R) : Vanishes n (f * g) :=
  hf.mul (vanishes_zero g)

theorem vanishes_one : Vanishes 1 f ↔ coeff 0 f = 0 := by
  simp [Vanishes]

theorem eq_zero_of_vanishes (hf : ∀ n, Vanishes n f) : f = 0 := by
  ext s
  rw [map_zero, hf (s.card + 1) s (Nat.lt_succ_self _)]

theorem leftRightInverse (h : f * g = 1) (hf : coeff 0 f = 1) :
    g * f = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  induction n with
  | zero => apply vanishes_zero
  | succ n ih =>
    have h₁ : Vanishes 1 (1 - f) := vanishes_one.mpr (by simp [hf])
    have e : (1 - f) * (g * f - 1) = g * f - 1 := by
      rw [sub_mul, one_mul, mul_sub f, ← mul_assoc f, h, one_mul,
        mul_one, sub_self, sub_zero]
    rw [Nat.add_comm, ← e]
    exact h₁.mul ih

end Series

open Series

variable {C : Type*} [Fintype C] [DecidableEq C]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

theorem Series.Vanishes.cut {f : Ser} {n : ℕ} (h : Vanishes n f)
    (side : Side) : Vanishes n (Window.cut side t u 0 f) := by
  intro s hs
  rw [coeff_cut, h s hs, map_zero]

theorem cut_fast_add_slow (n : ℕ) (f : Ser) :
    cut .fast t u n f + cut .slow t u n f = f := by
  ext s i j
  rw [map_add, coeff_cut, coeff_cut, Matrix.add_apply, mask_apply, mask_apply]
  simp only [Side.allows, ← not_le]
  split <;> simp_all

/-- Write the error x-1 as the sum p+q of its fast and slow parts.
Each surviving term contains at least two errors, in the indicated order. -/
private theorem quadratic {x p q : Series α R} {n : ℕ}
    (h : Vanishes n (x - 1)) (hp : Vanishes n p) (hq : Vanishes n q)
    (he : p + q = x - 1) :
    Vanishes (n+n) ((1-p)*x*(1-q) - 1) := by
  have e : (1-p)*x*(1-q) - 1 = -(p*(x-1)*(1-q)) - q*q := by
    rw [show x = p + q + 1 by rw [he, sub_add_cancel]]
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_add, add_mul, add_sub_cancel_right]
    abel
  rw [e]
  intro s hs
  rw [map_sub, map_neg, (hp.mul h).mul_right _ s hs, hq.mul hq s hs, neg_zero, sub_zero]

private theorem vanish_error (n : ℕ) : Vanishes (2 ^ n)
    ((iterate t u T n).1 * expo T * (iterate t u T n).2 - 1) := by
  induction n with
  | zero => simp [iterate, vanishes_one]
  | succ n ih =>
    rw [iterate, pow_succ, mul_two]
    simpa only [mul_assoc] using
      quadratic ih (ih.cut t u .fast) (ih.cut t u .slow) (cut_fast_add_slow _ _ _ _)

private theorem stable (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T (n + 1)).1 = coeff s (iterate t u T n).1 ∧
    coeff s (iterate t u T (n + 1)).2 = coeff s (iterate t u T n).2 := by
  have h := vanish_error t u T n
  rw [iterate]
  constructor
  · dsimp only
    rw [sub_mul, one_mul, map_sub, (h.cut t u .fast).mul_right _ s hs, sub_zero]
  · dsimp only
    rw [mul_sub, mul_one, map_sub, (h.cut t u .slow).mul_left _ s hs, sub_zero]

/-- Quadratic convergence. -/
theorem coeff_iterate (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T n).1 = coeff s (fast t u T) ∧
    coeff s (iterate t u T n).2 = coeff s (slow t u T) := by
  have h (k l : ℕ) (hk : s.card < 2 ^ k) (hl : k ≤ l) :
      coeff s (iterate t u T l).1 = coeff s (iterate t u T k).1 ∧
      coeff s (iterate t u T l).2 = coeff s (iterate t u T k).2 := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ l hl ih =>
      have hh : s.card < 2 ^ l := hk.trans_le (Nat.pow_le_pow_right (by decide) hl)
      obtain ⟨h₁, h₂⟩ := stable t u T l s hh
      rw [h₁, h₂]
      exact ih
  obtain hl | hl := le_total s.card n
  · exact h _ _ (Nat.lt_two_pow_self) hl
  · exact ⟨(h _ _ hs hl).1.symm, (h _ _ hs hl).2.symm⟩

@[simp]
theorem coeff_fast_empty : coeff 0 (fast t u T) = 1 :=
  (coeff_iterate_empty t u T 0).1

@[simp]
theorem coeff_slow_empty : coeff 0 (slow t u T) = 1 :=
  (coeff_iterate_empty t u T 0).2

/-- Factorization equation, in terms of the inverse factors. -/
theorem sandwich :
    fast t u T * expo T * slow t u T = 1 := by
  ext s : 1
  let n := s.card
  let x := (iterate t u T n).1
  let y := (iterate t u T n).2
  have hs : s.card < 2 ^ n := Nat.lt_two_pow_self
  have ha : Vanishes (2^n) (x - fast t u T) := fun r hr =>
    (map_sub _ _ _).trans (sub_eq_zero.mpr (coeff_iterate t u T n r hr).1)
  have hb : Vanishes (2^n) (y - slow t u T) := fun r hr =>
    (map_sub _ _ _).trans (sub_eq_zero.mpr (coeff_iterate t u T n r hr).2)
  have a := ((ha.mul_right (expo T)).mul_right (slow t u T)) s hs
  have b := (hb.mul_left (x * expo T)) s hs
  have e := vanish_error t u T n s hs
  rw [sub_mul, sub_mul, map_sub, sub_eq_zero] at a
  rw [mul_sub, map_sub, sub_eq_zero] at b
  rw [map_sub, sub_eq_zero] at e
  rw [← a, ← b]
  exact e

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
