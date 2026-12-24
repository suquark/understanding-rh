import RH.Digits.Parameters.BinaryCompute
import RH.Digits.Parameters.WeightParams
import Mathlib.Data.ZMod.Basic

/-! The row bounds and all label counts are fixed by the position.
The same permutation acts on all three columns before the lane correction. -/
namespace UniformDigits.Weight.Table
open Finset OneCompute
open BinaryCompute (Params)

variable {I J : Type} {v : Params} {n : ℕ}

def rowInput (v : Params) (w : I → Input) (k : ℕ) (i : I) : ℤ :=
  Program.input v (w i) (k+1)

def coefficient (v : Params) (w : I → Input) (a : ℕ) (i : I) : ℤ :=
  Program.value v (w i) a

/-- The selected pairs are indexed in lexicographic order. True is
the positive branch, false the negative branch. -/
structure Terms (v : Params) (n : ℕ) (I : Type) where
  count : ℕ
  π : I → Equiv.Perm (Fin n)
  w : Bool → Fin count → Fin n → I → Input
  t : Bool → Fin count → Fin n → I → Fan

namespace Terms
variable (T : Terms v n I)

def answer (b : Bool) (k : Fin T.count) (l : Fin n) (i : I) :=
  Program.run v (T.w b k l i) (T.t b k l i)

def signed (f : Answer → ℤ) (l : Fin n) (i : I) : ℤ :=
  (∑ k, f (T.answer true k ((T.π i).symm l) i)) - ∑ k, f (T.answer false k l i)

def z := T.signed Answer.z
def E (l : Fin n) (i : I) := Program.correction v.j (Program.expo v) (T.signed Answer.e l i)
def o (l : Fin n) (i : I) := Program.digit v.j (Program.expo v) (T.z l i) (T.signed Answer.e l i)

/-- The same scaling applies to every term, including the permuted lane. -/
theorem z_sub (l : Fin n) (i : I) :
    T.z l i - T.E l i = 2^v.j * (T.signed Answer.f l i -
      2 * (T.signed Answer.e l i / (2 * Program.den v))) := by
  have hz : T.z l i = 2^v.j * T.signed Answer.f l i -
      2^(v.j-Program.expo v) * T.signed Answer.e l i := by
    simp only [z, signed, answer, Program.run, Program.finish, sum_sub_distrib, ← mul_sum]
    ring
  change T.z l i - -(2^(v.j-Program.expo v) *
    (T.signed Answer.e l i % (2 * Program.den v))) = _
  rw [hz, Int.emod_def, ← Program.den_scale v]
  ring

theorem o_eq (l : Fin n) (i : I) :
    T.o l i = T.signed Answer.f l i - 2 * (T.signed Answer.e l i / (2 * Program.den v)) := by
  change (T.z l i - T.E l i) / 2^v.j = _
  rw [z_sub, Int.mul_ediv_cancel_left _ (by positivity)]

theorem E_eq (l : Fin n) (i : I) : T.E l i = T.z l i - 2^v.j * T.o l i := by
  rw [o_eq, ← z_sub, sub_sub_cancel]

theorem parity (l : Fin n) (i : I) :
    (T.o l i : ZMod 2) = (T.signed Answer.f l i : ZMod 2) := by
  rw [o_eq]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide,
    zero_mul, sub_zero]

def pull (f : J → I) : Terms v n J where
  count := T.count
  π j := T.π (f j)
  w b k l j := T.w b k l (f j)
  t b k l j := T.t b k l (f j)

end Terms

end UniformDigits.Weight.Table
