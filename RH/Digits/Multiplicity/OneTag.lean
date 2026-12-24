import RH.Digits.Multiplicity.TagStep
import RH.Digits.Multiplicity.OneBox

import RH.Digits.Arithmetic.OnePolynomial

/-!
At row n the tag order is min m n. Each upper factor advances the row
once, even after the order reaches m. A coefficient is multiplied only
at the target, outside the induction.
-/

namespace UniformDigits.OneTag

open Finset
open TagStep (Rules)
noncomputable section

variable {R P Ω : Type*} [CommRing R] [AddCommMonoid P]
variable {m r n : ℕ}

/-- The displacement of a product of k lower factors is a sum of k
points where the bound for one factor can fail. -/
inductive LowSum (L : P → Prop) : ℕ → P → Prop where
  | zero : LowSum L 0 0
  | add {k : ℕ} {p q : P} : LowSum L k p → L q → LowSum L (k+1) (p+q)

structure Frame (P : Type*) [AddCommMonoid P] (m r : ℕ) where
  Far : P → Prop
  B : ℕ → P → Prop
  reserve : ℕ → P → Prop
  Step : P → Prop
  Low : P → Prop
  Plus : P → Prop
  Right : P → Prop
  Below : ℕ → P → Prop
  Above : ℕ → P → Prop
  Band : P → Prop
  base : ∀ {n p}, B n p → Far p
  step : ∀ {n p q}, Plus q →
    (B (n+1) (p+q) → B n p) ∧ (reserve n p → reserve (n+1) (p+q))
  c_reserve : ∀ {n p}, n < r → B n p → (n = 0 ∧ Right p ∨ Above n p) → reserve n p
  plus_band : ∀ {n p q}, B (n+1) (p+q) → reserve n p → Plus q → Band q ∧ ¬ Plus 0
  low : ∀ {n k p q}, n+k ≤ r → B (n+k) (p+q) → LowSum Low k q →
    Far p ∧ (Below n p → Below (n+k) (p+q))
  opp : ∀ {n p}, Above n p → Below n p → False

variable {d : Rules R P Ω m} {g : Ω → Frame P m r} {lo hi x : R}

structure Letters (d : Rules R P Ω m) (g : Ω → Frame P m r) (lo hi : R) : Prop where
  pos : 0 < m
  low : d.F lo 0 (fun t => (g t).Low)
  plus : d.F hi 0 (fun t => (g t).Plus)
  one : d.F hi 1 (fun t p => ¬ (g t).Band p)

/-- Store just one ordinary bound and the largest usable positive tag.
The ordinary bound is needed even when no tag has yet been earned. -/
structure Marked (d : Rules R P Ω m) (g : Ω → Frame P m r) (n : ℕ) (x : R) : Prop where
  location : d.F x 0 (fun t p => (g t).B n p → (g t).reserve n p)
  gain : 0 < min m n → d.F x (min m n) (fun t p => ¬ (g t).B n p)

theorem Marked.read (hx : Marked d g n x) {k : ℕ}
    (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    d.F x k (fun t p => ¬ (g t).B n p) :=
  d.lower hk (le_min hm hn) (hx.gain (lt_of_lt_of_le hk (le_min hm hn)))

/-- For the first tag use the two bounds on the same upper letter.
For every subsequent tag we need only its predecessor, even at saturation. -/
theorem Marked.increment (hx : Marked d g n x)
    (s : Letters d g lo hi) : Marked d g (n+1) (hi*x) := by
  rw [mul_comm]
  constructor
  · exact d.coarse hx.location s.plus fun t _ _ hu hv hb =>
      ((g t).step hv).2 (hu (((g t).step hv).1 hb))
  generalize he : min m (n+1) = k
  rintro hk
  have hm : k ≤ m := by omega
  cases k with
  | zero => omega
  | succ k =>
    by_cases hz : k = 0
    · subst k
      have both := d.meet (d.ordinary hm s.plus) s.one
        (G := fun t p => (g t).Plus p ∧ ¬ (g t).Band p) fun _ _ => And.intro
      refine d.coarse_left hx.location both ?_
      intro t u w hu hw hb
      exact hw.2 ((g t).plus_band hb (hu (((g t).step hw.1).1 hb)) hw.1).1
    have kp : 0 < k := by omega
    refine d.sharp kp (Nat.succ_pos 0) hm hx.location s.plus
      (hx.read kp (by omega) (by omega)) s.one ?_
    intro t u w hu hw fail hb
    have bu := ((g t).step hw).1 hb
    obtain ⟨band,_⟩ := (g t).plus_band hb (hu bu) hw
    exact fail.elim (· bu) (· band)

def Under (g : Ω → Frame P m r) (n : ℕ) (t : Ω) (p : P) : Prop :=
  (g t).Far p → (g t).Below n p

/-- The terminal coefficient is fixed. Only earlier rows may need
one extra local factor. -/
def Target (g : Ω → Frame P m r) (q : Ω → P) : Prop :=
  ∀ t n, m ≤ n → n ≤ r → (g t).B n (q t) ∧ (g t).Above n (q t) ∧
    (n < r → ∀ p y, (g t).Step y → p + y = q t → (g t).B n p)

variable {h : ℕ}

theorem order_room (hm : 0 < m) (hh : h ∣ m) (hk : OnePolynomial.K m h ≤ n) :
    m+h ≤ n+1 := by
  have ht := Nat.pos_of_dvd_of_pos hh hm
  have hq := Nat.div_pos (Nat.le_of_dvd hm hh) ht
  have hK : h ≤ OnePolynomial.K m h :=
    le_trans (show h ≤ 2*h-1 by omega) (Nat.le_mul_of_pos_right _ hq)
  have bound := OnePolynomial.order_bound hm hh
  omega

end
end UniformDigits.OneTag
