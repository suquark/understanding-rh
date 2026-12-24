-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Tables.BillSigns
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Nat.Pairing

/-! Enumerate exactly one finite list of targets at a time. An integer
encodes dimensions, rational positions, a partition at each position,
integer coefficients, a positive rational rate, the list of primes and the rules. -/
@[expose] public section
open Certified Certified.Watch
namespace Certified.RationalRead
namespace Job
abbrev Format := Σ n m : ℕ, (Fin m → Grid) ×
    {c : Fin m → Fin n → ℕ // ColorLaw c} × (Fin n → ℚ)

def rawEquiv : RawCode ≃ Format where
  toFun x := ⟨x.n,x.m,x.site,⟨x.color,x.ok⟩,x.coeff⟩
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1.val,x.2.2.2.2,x.2.2.2.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance : Encodable RawCode := Encodable.ofEquiv _ rawEquiv
local instance primesOrd : LinearOrder Nat.Primes :=
  LinearOrder.lift' Subtype.val Subtype.val_injective

abbrev Data := List Nat.Primes × {c : RawCode // integerTarget c = true} × {q : ℚ // 0 < q}

def pack (j : Job) : Data :=
  (j.primes.sort (· ≤ ·),⟨j.cell,j.ok⟩,⟨j.rate,j.rate_pos⟩)
def unpack (x : Data) : Job :=
  ⟨x.1.toFinset,x.2.1.val,x.2.1.property,x.2.2.val,x.2.2.property⟩

theorem read_pack : Function.LeftInverse unpack pack := by
  rintro ⟨s,c,h,r,hr⟩
  simp [pack,unpack]

local instance : Encodable Nat.Primes := inferInstanceAs (Encodable { n : ℕ // n.Prime })
instance coding : Encodable Job := Encodable.ofLeftInverse pack unpack read_pack
end Job

end Certified.RationalRead
end
