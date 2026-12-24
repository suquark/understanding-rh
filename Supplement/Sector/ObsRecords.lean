import Supplement.Sector.ObsFan

/-! At each split, the first piece is the selected nonnegative integer
and the second is the signed input minus that integer. Keep the actual
stores and the corresponding two sets of endpoints, also at the last row. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget UniformDigits

namespace TicketInput.RationalView
open Placed BinaryCompute OneCompute
open Weight.Table (geo rowInput coefficient)

variable {I : Type}

def divide (S A B : Finset Grid) (x : I → ℤ) (u : I → ℕ) :=
  (copies (S ∪ A) u).both (copies B (fun i => x i - (u i:ℤ)))

open scoped Classical in
lemma union_eq {A B : Finset Grid} {A' B' : Finset Plane}
    (ha : realSites A = A') (hb : realSites B = B') :
    realSites (A ∪ B) = A' ∪ B' := by rw [real_union,ha,hb]

lemma divide_eq {S A B : Finset Grid} {S' A' B' : Finset Plane}
    (hs : realSites S = S') (ha : realSites A = A') (hb : realSites B = B')
    (x : I → ℤ) (u : I → ℕ) :
    (divide S A B x u).Names (BinaryChoice.division S' A' B' x u) :=
  (names_copies (union_eq hs ha) u).both (names_copies hb (fun i => x i - (u i:ℤ)))

variable (v : Params) (b : Bool) (k : Slot v) (w : I → Input) (t : I → Fan)

def inputs : Placed I :=
  let X := corners v b (x₀ v b k) (x₁ v b k)
  let Y := corners v b (y₀ v b k) (y₁ v b k)
  ((copies X (fun i => (w i).x)).both (copies Y (fun i => (w i).y))).both
    (copies X (fun i => (w i).A))

lemma inputs_eq : (inputs v b k w).Names ((geo v b k).inputs w) :=
  ((names_copies (real_X v b k) (fun i => (w i).x)).both
    (names_copies (real_Y v b k) (fun i => (w i).y))).both
    (names_copies (real_X v b k) (fun i => (w i).A))

def rows : Placed I := collect fun j : Fin (degree v) =>
  divide (store v (j.val+1)) (below v b k (j.val+1)) (above v b k (j.val+1))
    (rowInput v w j) (fun i => (w i).pick j)

lemma rows_eq : (rows v b k w).Names (Weight.Table.rows (geo v b k) w) :=
  names_collect fun j : Fin (degree v) =>
    divide_eq (real_store v (j.val+1)) (real_below v b k (j.val+1)) (real_above v b k (j.val+1))
      (rowInput v w j) (fun i => (w i).pick j)

def outputs : Placed I :=
  let x := coefficient v w 0
  let root := fun i => (picks (t i) 0).root
  let high := up v b 0 (hi v b k)
  let firstCut := divide ∅ (down v b 0 (hi v b k)) high x root
  let secondCut := divide ∅ (down v b 0 (lo v b k)) (up v b 0 (lo v b k))
    x (fun i => (picks (t i) 0).left)
  let lastCut := divide ∅
    (down v b 1 (lo v b k)) (up v b 1 (lo v b k)) (fun i => Weight.Program.value v (w i) 1)
    (fun i => (picks (t i) 1).left)
  (firstCut.both secondCut).both lastCut

lemma outputs_eq : (outputs v b k w t).Names (Weight.Table.outputs (geo v b k) w t) := by
  have s := real_down v b k 0 (hi v b k)
  have t' := real_up v b k 0 (hi v b k)
  have p := real_down v b k 0 (lo v b k)
  have q := real_up v b k 0 (lo v b k)
  have l := real_down v b k 1 (lo v b k)
  have r := real_up v b k 1 (lo v b k)
  rw [hi_eq] at s t'
  rw [lo_eq] at p q l r
  exact ((divide_eq real_empty s t' (coefficient v w 0) (fun i => (picks (t i) 0).root)).both
    (divide_eq real_empty p q
      (coefficient v w 0) (fun i => (picks (t i) 0).left))).both
    (divide_eq real_empty l r
      (fun i => Weight.Program.value v (w i) 1) (fun i => (picks (t i) 1).left))

def records : Placed I :=
  ((inputs v b k w).both (rows v b k w)).both (outputs v b k w t)

lemma records_eq : (records v b k w t).Names (Weight.Table.records (geo v b k) w t) :=
  ((inputs_eq v b k w).both (rows_eq v b k w)).both (outputs_eq v b k w t)

end TicketInput.RationalView
