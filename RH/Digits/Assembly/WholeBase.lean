-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Tables.WeightTableFamily
import RH.Digits.Tables.BinaryComputeTable
import RH.Geometry.Width.Axis
import Mathlib.Data.ZMod.Basic

/-!
Choose a complete vector of residues independently at each position.
The other endpoint holds the complementary vector for that position.
The quotient at the destination is a signed integer.
-/
namespace UniformDigits.Whole
open BinaryCompute
open OAI.NumberTheory.Transcendence.Tensor (Plane)

abbrev Base (v : Params) (n : ℕ) := ∀ j : Index v, Weight.Table.Raw (atPosition v j) n
abbrev Labels (v : Params) (n : ℕ) := Fin n → ZMod (2^v.N)
abbrev Block (v : Params) (n : ℕ) (j : Index v) :=
  Weight.Table.Raw (atPosition v j) n × Labels v n
abbrev Assign (v : Params) (n : ℕ) := ∀ j : Index v, Block v n j

variable (v : Params) (n : ℕ)

def baseZero : Base v n := fun j => Weight.Table.rawZero (atPosition v j) n
def blockZero (j : Index v) : Block v n j := (baseZero v n j, 0)
instance blockNonempty (j : Index v) : Nonempty (Block v n j) := ⟨blockZero v n j⟩
instance assignNonempty : Nonempty (Assign v n) := ⟨blockZero v n⟩

def old (i : Assign v n) : Base v n := fun j => (i j).1
def proj (j : Index v) (i : Assign v n) := (i j).1

def o (j : Index v) := (Weight.Table.rawTerms (atPosition v j) n).o
def z (j : Index v) := (Weight.Table.rawTerms (atPosition v j) n).z
def err (j : Index v) := (Weight.Table.rawTerms (atPosition v j) n).E

def Z (l : Fin n) (e : Base v n) : ℤ := ∑ j, z v n j l (e j)
def zLabel (j : Index v) (a : Weight.Table.Raw (atPosition v j) n) : Labels v n :=
  fun l => z v n j l a

def rightLabel (j : Index v) (b : Block v n j) : Labels v n := zLabel v n j b.1 - b.2
def uMinus (j : Index v) (l : Fin n) (b : Block v n j) : ℤ := (b.2 l).val
def uPlus (j : Index v) (l : Fin n) (b : Block v n j) : ℤ := (rightLabel v n j b l).val

def U (l : Fin n) (i : Assign v n) : ℤ :=
  (∑ j, uMinus v n j l (i j)) % 2^v.N
def V (l : Fin n) (i : Assign v n) : ℤ :=
  (∑ j, uPlus v n j l (i j)) % 2^v.N
def dividend (l : Fin n) (i : Assign v n) : ℤ := Z v n l (old v n i) - V v n l i
def k (l : Fin n) (i : Assign v n) : ℤ := dividend v n l i / 2^(v.m+v.a)
def y (l : Fin n) (i : Assign v n) : ℤ := U v n l i % 2^(v.m+v.a)

def splitHeight (v : Params) := (firstRadius v)^6000
noncomputable def xMinus (N : ℕ) : Plane := !₂[1,-(N:ℝ)]
noncomputable def xPlus (N : ℕ) : Plane := !₂[1,(N:ℝ)]

end UniformDigits.Whole
