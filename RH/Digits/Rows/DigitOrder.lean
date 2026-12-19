module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
/-! Keep the order in which the arithmetic calculation creates its indices. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

structure DigitOrder (X : Type) where
  n : ℕ
  enum : Fin n ≃ X

namespace DigitOrder
variable {X Y : Type}

def fin (n : ℕ) : DigitOrder (Fin n) := ⟨n,Equiv.refl _⟩

def empty : DigitOrder Empty :=
  ⟨0,⟨Fin.elim0,Empty.elim,fun i => i.elim0,fun x => x.elim⟩⟩

def bit : DigitOrder Bool :=
  ⟨2,⟨![false,true],fun b => if b then 1 else 0,by intro i;fin_cases i <;> rfl,by intro b;cases b <;> rfl⟩⟩

def optional (n : ℕ) : DigitOrder (Option (Fin n)) :=
  ⟨n+1,finSuccEquiv _⟩

def add (a : DigitOrder X) (b : DigitOrder Y) : DigitOrder (X ⊕ Y) :=
  ⟨a.n+b.n,finSumFinEquiv.symm.trans (a.enum.sumCongr b.enum)⟩

def pair (a : DigitOrder X) (b : DigitOrder Y) : DigitOrder (X × Y) :=
  ⟨a.n*b.n,finProdFinEquiv.symm.trans (a.enum.prodCongr b.enum)⟩

end DigitOrder
end OAI.NumberTheory.ExtendedRiemannHypothesis
