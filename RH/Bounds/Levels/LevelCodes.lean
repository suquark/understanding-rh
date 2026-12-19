module
public import RH.Bounds.Stage.StageHigh
public import RH.Prices.Places.Slopes.PlainArm

/-! A block has one output for each pair of a stage entry and a signal.
The stage gives both slopes. The rational root determines its height. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation High High.History
open NumberField Primes
namespace ExactPrice.Temperatures
open Offset
open FiniteSlopes DigitLabels

namespace Levels

def branch (A : ℕ) (u : Stage) (h : Height) : FiniteSlopes.Branch :=
  let d := Slopes.depth u
  ⟨Unit,Empty,Enumerate.unit,Enumerate.empty,fun _ => d+32*A,d-32*A,fun _ => 0,h⟩

def shared (A : ℕ) (r : Roots) : List FiniteSlopes.Branch :=
  r.values.map (fun u => branch A .third (high A r.k u))

variable {L : Type} {n : ℕ} (A : ℕ) (out : Fin n → L → ℤ)

def append (x y : FiniteSlopes.Sheet L) : FiniteSlopes.Sheet L :=
  ⟨x.J ⊕ y.J,Enumerate.sum x.order y.order,Sum.elim x.arm y.arm,
    Sum.elim x.coefficient y.coefficient⟩

def freshAt (a : BlockData) (len : ℕ) (e : len = a.roots.values.length) : FiniteSlopes.Sheet L :=
  let heights := a.heights A
  ⟨Fin len × Fin n,(Labels.fin len).pair (Labels.fin n),
    fun i => branch A a.stage (heights.get (i.1.cast (e.trans (a.length_heights A).symm))),
    fun i => out i.2⟩

def fresh (a : BlockData) := freshAt A out a a.roots.values.length rfl

def install (x : FiniteSlopes.Sheet L) : List BlockData → FiniteSlopes.Sheet L
  | [] => x
  | b :: bs => append (install x bs) (fresh A out b)

def build (x : FiniteSlopes.Sheet L) (b : Book) : FiniteSlopes.Sheet L :=
  install A out x (blocks b)

def fromWindows (x : FiniteSlopes.Sheet L) (q b m ell slots d : ℕ) (pick : Select)
    (D : Finset (ℚ × ℚ)) : FiniteSlopes.Sheet L × List FiniteSlopes.Branch :=
  let book := clusters q b m ell slots A d pick D
  (build A out x book, shared A book.last)

end Levels
end ExactPrice.Temperatures
end
