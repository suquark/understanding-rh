import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Use the same binary rows in the table and in the two endpoint maps.
The coefficient inc s x is the value of the square-free monomial s at x. -/
namespace BinaryExplicit.Comm

abbrev K := ZMod 2
abbrev H (X : Type) := X → Bool

variable {X : Type}

def v (k : H X) (j : X) : K := if k j then 1 else 0

variable [Fintype X]

def mass (k : H X) : K := ∑ i, v k i
abbrev Half (X : Type) [Fintype X] := {k : H X // mass k = 0}

instance halfNonempty (X : Type) [Fintype X] : Nonempty (Half X) :=
  ⟨⟨fun _ => false, by simp [mass,v]⟩⟩

def keep (a b : Bool) : K := if a then (if b then 1 else 0) else 1
def inc (a b : H X) : K := ∏ i, keep (a i) (b i)

variable [DecidableEq X]

def turn (j : X) (x : H X) : H X := fun i => if i = j then !(x i) else x i

omit [Fintype X] in
lemma twice (j : X) : Function.Involutive (turn j) := by
  intro x
  funext i
  by_cases h : i = j <;> simp [turn,h]

omit [Fintype X] in
lemma moved (i j : X) (x : H X) :
    v (turn j x) i + v x i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i; cases g : x j <;> simp [v,turn,g]
  · simp [turn,v,h,CharTwo.add_self_eq_zero]

lemma toggle (j : X) (x : H X) : mass (turn j x) + mass x = 1 := by
  simp [mass, ← Finset.sum_add_distrib, moved]

/-- One bit restores the full alphabet. -/
def pairEquiv (j : X) : Half X × Bool ≃ H X where
  toFun p := if p.2 then turn j p.1.val else p.1.val
  invFun x := if h : mass x = 0 then (⟨x,h⟩,false) else
    (⟨turn j x,by
      have u := toggle j x
      have one := (by decide : ∀ t : K, t ≠ 0 → t = 1) _ h
      rw [one] at u
      exact add_right_cancel (u.trans (zero_add _).symm)⟩,true)
  left_inv := by
    rintro ⟨x,b⟩
    have u := toggle j x.val
    rw [x.property,add_zero] at u
    cases b <;> simp [u,x.property,twice j _]
  right_inv := by
    intro x
    by_cases h : mass x = 0 <;> simp [h,twice j _]

end BinaryExplicit.Comm
