module
public import RH.Digits.Residues.Survey.ResidueSample
import Mathlib.Tactic.Linarith

/-! The least upper bound among the listed lifts is the largest common
admissible reading. A single pass computes it, including ties. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue
open RationalOnly Issue

namespace Sample
variable {p : ℕ} [Fact p.Prime] (u : Reading → Amount)

def ceiling (a : Sample p) := u (Issue.global a.lift.code)

def best (a : Sample p) : List (Sample p) → Amount
  | [] => a.ceiling u
  | b :: l =>
    if a.lift.same b.lift then (b.ceiling u).smaller (best a l) else best a l

lemma attained (a : Sample p) (l : List (Sample p)) :
    ∃ b ∈ a :: l, a.name = b.name ∧
      (a.best u l).val = (b.ceiling u).val := by
  induction l with
  | nil => exact ⟨a,List.mem_cons_self,rfl,rfl⟩
  | cons b l ih =>
    obtain ⟨c,hc,eq,h⟩ := ih
    have mem : c ∈ a :: b :: l := by simp only [List.mem_cons] at hc ⊢; tauto
    rw [best]
    split
    next yes =>
      rw [Amount.val_smaller]
      rcases le_total (b.ceiling u).val (best u a l).val with lo|hi
      · exact ⟨b,List.mem_cons_of_mem _ List.mem_cons_self,(Lift.same_iff ..).mp yes,
          min_eq_left lo⟩
      · exact ⟨c,mem,eq,(min_eq_right hi).trans h⟩
    next => exact ⟨c,mem,eq,h⟩

lemma below (a b : Sample p) {l : List (Sample p)} (m : b ∈ l) (e : a.name = b.name) :
    (a.best u l).val ≤ (b.ceiling u).val := by
  induction l with
  | nil => cases m
  | cons c l ih =>
    rw [best]
    rcases List.mem_cons.mp m with rfl|h
    · rw [ite_eq_left ((Lift.same_iff ..).mpr e),Amount.val_smaller]
      exact min_le_left .. 
    · split
      · rw [Amount.val_smaller]
        exact (min_le_right ..).trans (ih h)
      · exact ih h

def gain (l : List (Sample p)) (a : Sample p) :=
  ((a.best u l).scale a.factor).add a.shift

def accepts (f : Lin Reading) (pool : List (Sample p)) (r : Amount) (a : Sample p) : Bool :=
  !(((gain u pool a).add (r.scale 5)).le (f.calcAt u))

theorem accepts_iff (f : Lin Reading) (pool : List (Sample p)) (r : Amount) (a : Sample p) :
    accepts u f pool r a = true ↔ f.eval (read u) < (gain u pool a).val + 5*r.val := by
  have test (x y : Amount) : (!x.le y) = true ↔ y.val < x.val := by
    rw [← not_le,← Amount.le_iff]
    cases x.le y <;> decide
  rw [accepts,test,Amount.val_add,Amount.val_scale,Lin.correct]
  norm_num
  rfl

def pick (f : Lin Reading) (l pool : List (Sample p)) (r : Amount) :=
  l.find? (accepts u f pool r)

theorem wins (f : Lin Reading) (l pool : List (Sample p)) (r : Amount) (incl : l ⊆ pool)
    (pass : ¬ (alarm f r l pool).holds 0 (read u)) :
    ∃ a, pick u f l pool r = some a ∧ a ∈ l ∧
      f.eval (read u) < (gain u pool a).val + 5*r.val := by
  unfold pick
  cases h : l.find? (accepts u f pool r) with
  | some a => exact ⟨a,rfl,List.mem_of_find?_eq_some h,
      (accepts_iff ..).mp (List.find?_some h)⟩
  | none =>
    obtain ⟨a,ha,all⟩ := (clear ..).mp pass
    obtain ⟨b,m,eq,hb⟩ := a.attained u pool
    have n : b ∈ pool := by
      rcases List.mem_cons.mp m with rfl|mem
      · exact incl ha
      · exact mem
    apply False.elim
    apply List.find?_eq_none.mp h a ha
    rw [accepts_iff,gain,Amount.val_add,Amount.val_scale,hb]
    exact all b n eq

end Sample
end ExactPrice.Residue
end
