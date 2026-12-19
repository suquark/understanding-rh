module
public import RH.Certificates.Tables.SparsePrime
public import Mathlib.Algebra.Field.ZMod
public import RH.Certificates.Detection.RationalDetector
public import RH.Bounds.Lower.DemandIce

/-! The mirror calculation uses the entries in the prime field.
For each ordered layout of n cells there are p^n - 1 nonzero vectors.
The zero coefficients in code are placeholders for calls to the
field-independent layout operations. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open RationalRead PriceDescent
abbrev PrimeTable (p : ℕ) [Fact p.Prime] :=
  Σ n m : ℕ, (Fin m → Grid) × {c : Fin m → Fin n → ℕ // ColorLaw c} ×
    {a : Fin n → ZMod p // a ≠ 0}

variable {p : ℕ} [Fact p.Prime]

def PrimeTable.code (a : PrimeTable p) : RawCode :=
  ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1.val,0,a.2.2.2.1.property⟩

def PrimeTable.entries (a : PrimeTable p) : Fin a.code.n → ZMod p := a.2.2.2.2.val

theorem PrimeTable.live (a : PrimeTable p) : a.entries ≠ 0 := a.2.2.2.2.property

noncomputable def PrimeTable.name (a : PrimeTable p) : Live (ZMod p) Plane :=
  Live.of (a.code.layout.map Survey.site) a.entries a.live

variable (c : RawCode) (v : Fin c.n → ZMod p)

def column (h : v ≠ 0) : PrimeTable p := ⟨c.n,c.m,c.site,⟨c.color,c.ok⟩,v,h⟩

theorem column_ok (h : v ≠ 0) :
    (column c v h).name.val = (Raw.of (c.layout.map Survey.site) v).obj := rfl

end ExactPrice.Residue.Room
end
