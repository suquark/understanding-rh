module
public import RH.Digits.Rows.DigitOrder
public import RH.Digits.Recovery.Geometry.ExactSites
public import RH.Digits.Comparison.LowSignal
public import RH.Digits.Comparison.DigitIndex

/-! Keep the points that generated each cell and the depth of its
destination. No reconstruction from a convex set is necessary. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Primes

namespace Digit
variable {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

def sizeQ (d : Digit s) : ℚ :=
  (if d.low then (s.m : ℚ) ^ 5 else s.N - (d.j : ℚ) + (d.pad.val + 1 : ℚ)) ^ 20

theorem cast_size (d : Digit s) : (d.sizeQ : ℝ) = d.R := by
  by_cases h : d.low <;> simp [sizeQ, R, r, h]
end Digit

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
  {E F I J : Type} {L : Band}

abbrev IntervalTable := Finset (ℚ × ℚ)

inductive LowRule where
  | scale (k : ℕ)
  | fixed (B : IntervalTable)

def LowRule.read (D : IntervalTable) : LowRule → IntervalTable
  | .scale k => D.image fun t => (t.1/(k:ℚ),t.2/(k:ℚ))
  | .fixed B => B

open scoped Classical
structure LowPoints (L : Band) (a : I → Low Q E) where
  order : DigitOrder I
  points : I → Finset ExactSites.Coord
  speed : I → ℚ
  hull : ∀ i, (a i).cell = Cell.hull ((points i).image ExactSites.point)
  height : ∀ i, (speed i : ℝ) = (a i).v
  rule : I → LowRule
  digits_ok : ∀ D : Finset (ℚ × ℚ), L.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))) →
    ∀ i, (a i).S.intervals = (LowRule.read D (rule i)).image (fun p => ((p.1:ℝ),(p.2:ℝ)))

namespace LowPoints
variable {a : I → Low Q E} {b : J → Low Q F}

def digitsAt (u : LowPoints L a) (D : IntervalTable) (i : I) := LowRule.read D (u.rule i)

def pair (u : LowPoints L a) (v : LowPoints L b) :
    LowPoints L (Sum.elim (fun i => (a i).comap (Prod.fst : E × F → E))
      (fun j => (b j).comap Prod.snd)) where
  order := u.order.add v.order
  points := Sum.elim u.points v.points
  speed := Sum.elim u.speed v.speed
  hull i := by cases i with
    | inl i => exact u.hull i
    | inr j => exact v.hull j
  height i := by cases i with
    | inl i => exact u.height i
    | inr j => exact v.height j
  rule := Sum.elim u.rule v.rule
  digits_ok D h i := by cases i with
    | inl i => exact u.digits_ok D h i
    | inr j => exact v.digits_ok D h j

end LowPoints
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
