import Mathlib.Tactic.Ring
import RH.Digits.Arithmetic.Quotient
import Mathlib.Data.Int.ModEq

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A residue of the entire sum can be copied at once. -/

namespace UniformDigits.PositiveRead
open Finset

/-- The support function of a segment starting at the origin. -/
def Spoke (h : ℝ × ℝ → ℝ) : Prop :=
  ∃ v : ℝ × ℝ, ∀ p, h p = max (v.1*p.1 + v.2*p.2) 0

/-- The two middle records need only be supplied on segments.
The resulting residue is available on their hull. -/
structure Rules (K Ω : Type*) (q : ℤ) where
  support : K → ℝ × ℝ → ℝ
  hull : K → K → K
  support_hull : ∀ U V p, support (hull U V) p = max (support U p) (support V p)
  read : K → (Ω → ℤ) → Prop
  const : ∀ U c, read U (fun _ => c)
  localOp : ∀ {U x y}, read U x → read U y → ∀ f : ℤ → ℤ → ℤ,
    read U (fun w => f (x w) (y w))
  shrink : ∀ {U V x}, read U x → (∀ p, support V p ≤ support U p) → read V x
  merge : ∀ {U V x}, read U x → read V x → read (hull U V) x
  residue : ∀ (e : ℕ) {U V W D} {x y z b : Ω → ℤ},
    read U x → read V y → read W z → read D b →
    Spoke (support V) → Spoke (support D) →
    (∀ w, (x w + y w) % q^e = (z w + b w) % q^e) →
    (∀ p, max (support V p) (support D p) ≤
      max (min (support U p) (support V p)) (min (support W p) (support D p))) →
    read (hull V D) (fun w => (x w + y w) % q^e)

variable {K Ω : Type*} {q : ℤ}

namespace Rules
variable (R : Rules K Ω q)

theorem apply {U : K} {x : Ω → ℤ} (h : R.read U x) (f : ℤ → ℤ) :
    R.read U (fun w => f (x w)) := R.localOp h h (fun a _ => f a)

theorem sum {ι : Type*} {U : K} (s : Finset ι) (f : ι → Ω → ℤ)
    (h : ∀ i ∈ s, R.read U (f i)) :
    R.read U (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.const U 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact R.localOp (h i (mem_insert_self i s))
      (ih (fun j hj => h j (mem_insert_of_mem hj))) (· + ·)

end Rules

/-- At the splitting line the two segment supports agree. Off the line
the larger segment is covered by the corresponding holding polytope. -/
theorem cover_at {s ℓ t δ x z g ψ : ℝ} (hδ : 0 < δ)
    (hg : g = 3 / δ * max (s - t * ℓ) 0) (hψ : ψ = 3 * max ℓ 0)
    (hx : (t + δ) * ℓ ≤ s → g ≤ x) (hz : s ≤ (t + δ) * ℓ → ψ ≤ z) :
    max g ψ ≤ max (min x g) (min z ψ) := by
  have hg' : g = 3 * max ((s - t * ℓ) / δ) 0 := by
    have hd := max_div_div_right hδ.le (s - t * ℓ) 0
    rw [zero_div] at hd
    rw [hg, hd, div_mul_eq_mul_div, mul_div_assoc]
  rcases le_total ((t + δ) * ℓ) s with h | h
  · have hle : ψ ≤ g := by
      rw [hg', hψ]
      exact mul_le_mul_of_nonneg_left (max_le_max ((le_div_iff₀ hδ).mpr (by linarith)) le_rfl)
        (by norm_num)
    rw [max_eq_left hle, min_eq_right (hx h)]
    exact le_max_left ..
  · have hle : g ≤ ψ := by
      rw [hg', hψ]
      exact mul_le_mul_of_nonneg_left (max_le_max ((div_le_iff₀ hδ).mpr (by linarith)) le_rfl)
        (by norm_num)
    rw [max_eq_right hle, min_eq_right (hz h)]
    exact le_max_right ..

end UniformDigits.PositiveRead
