module

public import RH.Digits.Corrections.Polynomial.Build
public import RH.Digits.Corrections.Window.Lists

/-! A coefficient is addressed by the multiset of its letters. For a
product we enumerate both summands of the multiset, and count the ways
to distribute copies. The time test uses only rational arithmetic. -/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
open Window
open scoped Window.Sequence

abbrev Programs (C : Type) (B : ℕ) := Multiset (Letter B) → Program C B

namespace Build
variable {C : Type} {B : ℕ}

def constant (e : Program C B) : Programs C B :=
  fun s => if s = 0 then e else zero

def letters (g : Grid C) : List (Letter B) → Program C B
  | [] => one
  | a :: as => .mul (letter g a) (letters g as)

def expo (g : Grid C) : Programs C B := fun s => letters g s.sort

def diff (f h : Programs C B) : Programs C B := fun s =>
  .add (f s) (scale (-1) (h s))

def mul (f h : Programs C B) : Programs C B := fun s =>
  if s = 0 then .mul (f 0) (h 0)
  else
    let pairs := s.antidiagonal
    sum pairs.toFinset fun ij => scale (pairs.count ij) (.mul (f ij.1) (h ij.2))

def keep (side : Side) (u : ℚ) (n : ℕ) (d : ℚ) : Bool :=
  match side with
  | .fast => decide (n*u ≤ d)
  | .slow => decide (d < n*u)

variable [DecidableEq C]

def cut (g : Grid C) (side : Side) (u : ℚ) (offset : ℕ) (f : Programs C B) : Programs C B :=
  fun s => restrict g (fun i j => keep side u (s.card+offset) (g.time i-g.time j)) (f s)

/-- The constant term stays one. At positive degrees subtract precisely
the part of the residual on the specified side of the slope. -/
def correction (g : Grid C) (side : Side) (u : ℚ) (f : Programs C B) : Programs C B :=
  fun s => if s = 0 then one else scale (-1) (cut g side u 0 f s)

def refinePair (g : Grid C) (u : ℚ) : ℕ → Programs C B × Programs C B
  | 0 => (constant one, constant one)
  | n+1 =>
    let a := refinePair g u n
    let e := mul (mul a.1 (expo g)) a.2
    (mul (correction g .fast u e) a.1, mul a.2 (correction g .slow u e))

def factor (g : Grid C) (u : ℚ) (side : Side) (n : ℕ) : Programs C B :=
  match side with
  | .fast => (refinePair g u n).1
  | .slow => (refinePair g u n).2

def insert (g : Grid C) (n : ℕ) (j : Fin B) : Programs C B :=
  let pre := fun u => mul (factor g u .fast n) (expo g)
  let window := mul (pre g.lower) (factor g g.upper .slow n)
  let mark := fun u => cut g .fast u 1
    (mul (mul (pre u) (constant (maskedPad g j))) (factor g u .slow n))
  diff (mul window (mark g.upper)) (mul (mark g.lower) window)

end Build
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
