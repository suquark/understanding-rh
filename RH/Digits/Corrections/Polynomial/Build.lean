module

public import RH.Digits.Corrections.Polynomial.Expr
public import RH.Digits.Corrections.Window.Definitions
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.ProdSigma

/-! The operations below build a matrix formula before receiving any matrices.
A cell has a rational time. A test compares two such times and keeps a block
or inserts a zero diagonal. A sum contains one copy of each listed summand. -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
open Window

structure Grid (C : Type) where
  cells : List C
  time : C → ℚ
  lower : ℚ
  upper : ℚ

abbrev Program (C : Type) (B : ℕ) := Expr C (Letter B)

namespace Build

variable {C I : Type} {B : ℕ}

def zero : Program C B := .diag 0 (fun _ => false)
def one : Program C B := .diag 1 (fun _ => true)
def scale (z : ℤ) (e : Program C B) : Program C B := .mul (.diag z (fun _ => true)) e

def fold (f : I → Program C B) : List I → Program C B
  | [] => zero
  | [x] => f x
  | x :: y :: t => .add (f x) (fold f (y :: t))

def sum [LinearOrder I] (s : Finset I) (f : I → Program C B) : Program C B :=
  fold f (s.sort (· ≤ ·))

def pin [DecidableEq C] (i : C) : Program C B := .diag 1 (fun j => decide (i = j))

def blocks (g : Grid C) (keep : C → C → Bool) (a : C → C → Program C B) : Program C B :=
  fold (fun ij : C × C => if keep ij.1 ij.2 then a ij.1 ij.2 else zero)
    (g.cells.product g.cells)

def letter (g : Grid C) (l : Letter B) : Program C B :=
  blocks g (fun _ _ => true) (fun i j => .block i j l)

def maskedPad (g : Grid C) (j : Fin B) : Program C B :=
  blocks g (fun a b => decide (g.lower ≤ g.time a - g.time b))
    (fun a b => .block a b (.pad j))

def restrict [DecidableEq C] (g : Grid C) (keep : C → C → Bool) (e : Program C B) : Program C B :=
  blocks g keep (fun i j => .mul (.mul (pin i) e) (pin j))

end Build
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
