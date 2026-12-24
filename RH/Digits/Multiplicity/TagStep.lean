-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Multiplicity.Boxes
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Multiplicity rules for products, restrictions and integral linear combinations. -/

namespace UniformDigits.TagStep

open Finset
noncomputable section

variable {R P Ω : Type*} [CommRing R] [AddCommMonoid P]
variable {m r a h : ℕ}

/-- Index zero is an ordinary read. It may be used as a positive
tag with zero representative, but a tag alone does not give the read. -/
structure Rules (R P Ω : Type*) [CommRing R] [AddCommMonoid P] (m : ℕ) where
  F : R → ℕ → (Ω → P → Prop) → Prop
  zero : ∀ {j D}, j ≤ m → F 0 j D
  add : ∀ {x y j D}, F x j D → F y j D → F (x + y) j D
  neg : ∀ {x j D}, F x j D → F (-x) j D
  ordinary : ∀ {x j D}, j ≤ m → F x 0 D → F x j D
  lower : ∀ {x i j D}, 0 < i → i ≤ j → F x j D → F x i D
  weak : ∀ {x j D E}, F x j D → (∀ t p, D t p → E t p) → F x j E
  meet : ∀ {x j D E G}, F x j D → F x j E → (∀ t p, D t p → E t p → G t p) → F x j G
  coarse : ∀ {x y j D E G}, F x j D → F y 0 E →
    (∀ t u v, D t u → E t v → G t (u + v)) → F (x * y) j G
  sharp : ∀ {x y i k D E A B G}, 0 < i → 0 < k → i + k ≤ m →
    F x 0 D → F y 0 E → F x i A → F y k B →
    (∀ t u v, D t u → E t v → (A t u ∨ B t v) → G t (u + v)) →
    F (x * y) (i + k) G

variable {d : Rules R P Ω m} {x : R}

theorem Rules.coarse_left (d : Rules R P Ω m) {x y j D E G} (hx : d.F x 0 D) (hy : d.F y j E)
    (back : ∀ t u v, D t u → E t v → G t (u+v)) : d.F (x*y) j G := by
  rw [mul_comm]
  exact d.coarse hy hx fun t u v hu hv => add_comm v u ▸ back t v u hv hu

theorem Rules.nat_mul {x : R} {j D} (hm : j ≤ m) (hx : d.F x j D)
    (k : ℕ) : d.F ((k : R) * x) j D := by
  induction k with
  | zero => simpa using (d.zero (D := D) hm)
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul]; exact d.add ih hx

theorem Rules.sum_mem {j D} (hm : j ≤ m) {f : ℕ → R}
    {indices : Finset ℕ} (hf : ∀ i ∈ indices, d.F (f i) j D) :
    d.F (∑ i ∈ indices, f i) j D := by
  induction indices using Finset.induction_on with
  | empty => simpa using (d.zero (D := D) hm)
  | @insert i indices hi ih =>
    rw [sum_insert hi]
    exact d.add (hf _ (mem_insert_self _ _)) (ih fun k hk => hf _ (mem_insert_of_mem hk))

theorem Rules.sum {j D} (hm : j ≤ m) {f : ℕ → R}
    {n : ℕ} (hf : ∀ i < n, d.F (f i) j D) :
    d.F (∑ i ∈ range n, f i) j D :=
  Rules.sum_mem hm fun i hi => hf i (mem_range.mp hi)

theorem Rules.int_mul {j D} (hm : j ≤ m) (hx : d.F x j D)
    (k : ℤ) : d.F ((k : R) * x) j D := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast]
    exact Rules.nat_mul hm hx k
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul]
    exact d.neg (Rules.nat_mul hm hx k)

end
end UniformDigits.TagStep
