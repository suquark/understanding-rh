import Examples.ReadingExamples
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/- Examples 42 and 74. The high and low bits belong to the same column.
Rows and powers keep their respective totals one and three. -/
namespace SectorLabels
open Finset
abbrev Bit := Fin 2
abbrev Pair := Fin 4
abbrev F := ZMod 2

def cut : Pair ≃ Bit × Bit where
  toFun i := (⟨i.val/2, by omega⟩, ⟨i.val%2, by omega⟩)
  invFun b := ⟨2*b.1.val+b.2.val, by omega⟩
  left_inv := by intro u; fin_cases u <;> rfl
  right_inv := by rintro ⟨x,y⟩;fin_cases x <;> fin_cases y <;> rfl

def bin (x u e : ℕ) := Nat.choose u e * x^(u-e)
def entry (x y : ℕ) (e : Bit) (u : Pair) :=
  bin x u.val e.val * bin y (3-u.val) (1-e.val)
def same {α : Type} [DecidableEq α] (a b : α) : F := if a=b then 1 else 0
def table (x y : Bit) (e : Bit) (u : Pair) : F :=
  (entry x.val y.val e u : F)

/-- Includes (0,0) and (1,1). No conditioning on the assignment
is needed in order to relabel the columns. -/
theorem split : ∀ x y e u, table x y e u =
    (if (cut u).1 = 0 then (y.val : F) else (x.val : F)) * same e (cut u).2 := by decide

def opposite (b : Bit) : Bit := ⟨1-b.val,by omega⟩

theorem one : ∀ x e u, table x (opposite x) e u =
    same x (cut u).1 * same e (cut u).2 := by decide

def read (x : Bit) : ℕ := 5+2*x.val
theorem recovered : ∀ b e u,
    ((entry (Nat.choose (read b) 2) (Nat.choose (read (opposite b)) 2) e u : ℕ) : F)
      = same b (cut u).1 * same e (cut u).2 := by decide

theorem vanish : ∀ e u, ((entry (Nat.choose 5 2) (Nat.choose 5 2) e u : ℕ) : F) = 0 := by
  decide

variable {n : ℕ}
private theorem shared (a b : Fin n → Bit) :
    (∏ i, same (a i) (b i)) = same a b := by
  by_cases h : a=b
  · subst b; simp [same]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [same,hi])]
    simp [same,h]

/-- Works with any assignment, including a permutation of the original word.
The left side is a slice of one array; the relabelling cut is fixed for all of them. -/
theorem words (z e : Fin n → Bit) (u : Fin n → Pair) :
    (∏ i, table (z i) (opposite (z i)) (e i) (u i)) =
      same z (fun i => (cut (u i)).1) * same e (fun i => (cut (u i)).2) := by
  simp only [one, Finset.prod_mul_distrib]
  rw [shared z (fun i => (cut (u i)).1),shared e (fun i => (cut (u i)).2)]

/-- The rewriting commutes with the sum over assignments and
with multiplication by all the other entries of a coefficient table. -/
theorem whole {I : Type} [Fintype I] (A : I → F) (f : I → Fin n → Bit)
    (e : Fin n → Bit) (u : Fin n → Pair) :
    (∑ i, A i * ∏ j, table (f i j) (opposite (f i j)) (e j) (u j)) =
      (∑ i, A i * same (f i) (fun j => (cut (u j)).1)) * same e (fun j => (cut (u j)).2) := by
  simp only [words, Finset.sum_mul, mul_assoc]

end SectorLabels
