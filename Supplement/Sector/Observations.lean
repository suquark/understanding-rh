import Supplement.Sector.ObsSeed
import Supplement.Sector.ObsRecords

/-! Each position keeps the ordinary raw table and its two share
vectors. The axis receives the signed quotient. The auxiliary residues
and the output belong only to the enlarged view. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget UniformDigits

namespace TicketInput
open Placed BinaryCompute
open Weight.Table (Raw chosen)

variable (v : Params) (n : ℕ)

namespace RationalView

def raw : Placed (Raw v n) :=
  ((seed v n).pull Prod.fst).both
    (collect fun b => collect fun k : Slot v => collect fun l : Fin n =>
      (records v b k (Weight.Table.Pair.input v) (Weight.Table.Pair.fan v)).pull (chosen b k l))

lemma raw_eq : (raw v n).Names (Weight.Table.rawView v n) :=
  ((seed_eq v n).pull Prod.fst).both
    (names_collect fun b => names_collect fun k : Slot v => names_collect fun l : Fin n =>
      (records_eq v b k (Weight.Table.Pair.input v) (Weight.Table.Pair.fan v)).pull (chosen b k l))

attribute [local instance] fieldCode

def physical (j : Index v) : Placed (Whole.Block v n j) :=
  (single (vec 1 (-(Whole.splitHeight v:ℚ))) Prod.snd).both
    (single (vec 1 (Whole.splitHeight v)) (Whole.rightLabel v n j))

def block (j : Index v) : Placed (Whole.Block v n j) :=
  ((raw (atPosition v j) n).pull Prod.fst).both (physical v n j)

lemma block_eq (j : Index v) : (block v n j).Names (Whole.atBase v n j) := by
  let h := Whole.splitHeight v
  have lo : Survey.site (vec 1 (-(h:ℚ))) = Whole.xMinus h := by
    rw [site_vec,Rat.cast_one,Rat.cast_neg,Rat.cast_natCast,Whole.xMinus]
  have hi : Survey.site (vec 1 h) = Whole.xPlus h := by
    rw [site_vec,Rat.cast_one,Rat.cast_natCast,Whole.xPlus]
  exact ((raw_eq (atPosition v j) n).pull Prod.fst).both
    ((names_single lo Prod.snd).both (names_single hi (Whole.rightLabel v n j)))

def digits : Placed (Whole.Assign v n) :=
  collect fun j : Index v => (block v n j).pull (fun a : Whole.Assign v n => a j)

lemma digits_eq : (digits v n).Names (View.pi (Whole.atBase v n)) :=
  names_collect fun j : Index v =>
    (block_eq v n j).pull (fun a : Whole.Assign v n => a j)

end RationalView
open RationalView

def observations : Placed (Whole.Assign v n) :=
  (digits v n).both (single (vec 1 0) (fun i l => Whole.k v n l i))

theorem observations_iff : (observations v n).Names (Whole.table v n) :=
  (digits_eq v n).both (names_single site_axis (fun i l => Whole.k v n l i))

end TicketInput
