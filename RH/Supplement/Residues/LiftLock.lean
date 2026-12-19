module
public import RH.Supplement.Residues.LiftDirect
public import RH.Supplement.Residues.LiftRational
public import RH.Digits.Residues.Rules.IndexWords

/-! Build the two functions once. No eventuality hypothesis and no table
occurs in the arguments of freeze. Each later query uses that same pair. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open RationalRead
namespace Work
attribute [local instance] nf pb
variable (b : Work) (e : Amount) (x : Reading → Amount)

theorem entry_same (g : GroundInput) (l : List Amount)
    {c d : RawCode} (h : c.equal d = true) :
    Claim.entry g l (.inl c) = Claim.entry g l (.inl d) := by
  have eq : Certificate.name (.inl c) = Certificate.name (.inl d) :=
    Quotient.sound (s:=Certificate.same) (by
      change (true && c.equal d) = true
      rw [h]
      rfl)
  simp only [Claim.entry,Certificate.answer,Certificate.fetch,eq,globalBit]

theorem ordinary_same {g : GroundInput} {l : List Amount} {c d : RawCode}
    (h : c.equal d = true) :
    b.H e (Claim.entry g l) (.inl c) = b.H e (Claim.entry g l) (.inl d) := by
  unfold H
  induction b.sites with
  | nil => exact entry_same _ _ h
  | cons p a ih => exact respects (b.quote e (Claim.entry g l) p) (uniform_offer _ _ _ _) _ h ih

structure Pair where
  H : RawCode → Amount
  J : Nat.Primes → RawCode → Option Amount

def freeze (d : ℕ) (ok : b.legal) : Option Pair :=
  let e := Grid.rounding d
  (b.fast d ok).map fun (_,y) =>
    ⟨fun c => b.H e y (.inl c),fun p => reduce (b.quote e y p)⟩

variable {b}
structure Ready (b : Work) (e : Amount) (y : Reading → Amount) (s : Pair) : Prop where
  original : b.original.holds 0 (read (b.H e y))
  fixed : ∀ c, s.H c = b.H e y (.inl c)
  ordinary : ∀ {c d}, c.equal d = true → s.H c = s.H d
  selected : ∀ p ∈ b.sites, s.J p = reduce (b.quote e y p)
  any : ∀ p ∈ b.sites, ∀ c u, s.J p c = some u → u.val ≤ (s.H c).val
  zero : ∀ p ∈ b.sites, ∀ c, (∀ i, c.coeff i = (c.coeff i).num) →
    (s.J p c = none ↔ modEntries p.val c = 0)
  agrees : ∀ p ∈ b.sites, ∀ a a' : Lift p.val, a.name = a'.name →
    s.J p a.code = s.J p a'.code
  groups : b.valid e y

variable (b)
theorem frozen_before (d : ℕ) (ok : b.legal) :
    ∃ s y, b.freeze d ok = some s ∧ Ready b (Grid.rounding d) y s := by
  obtain ⟨l,y,h,cert⟩ := (b.produced_fast d ok).1
  unfold freeze
  rw [h]
  refine ⟨_,y,rfl,cert.original,fun _ => rfl,?_,fun _ _ => rfl,?_,?_,?_,cert.groups⟩
  · intro c f hc
    change b.H _ y _ = b.H _ y _
    rw [cert.answer]
    exact ordinary_same _ _ hc
  · intro p hp c u val
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp val
    rw [(Lift.get_ok ..).mp ha]
    exact (b.all_at _ _ cert.groups hp).cap a
  · exact fun p _ c => absent _ c
  · intro p hp a a' he
    change reduce _ _ = reduce _ _
    rw [present,present,(b.all_at _ _ cert.groups hp).same a a' he]

end Work
end ExactPrice.Residue.Room
end
