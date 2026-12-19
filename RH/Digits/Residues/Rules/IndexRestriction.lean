module
public import RH.Digits.Residues.Rules.IndexWords
public import RH.Certificates.Tables.SparsePrime

/-! Check one finite list of local factors over the prime field.
The same kernel test over the rationals is used in the ground program. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room

open RationalRead
variable {p : ℕ} [Fact p.Prime] (a b : PrimeTable p)

abbrev Matrix := RationalRead.Kernel Grid (Fin a.code.n) (Fin b.code.n) (ZMod p)

def correct (A : Matrix a b) : Bool :=
  A.check (rel a.code) (rel b.code) a.entries b.entries

noncomputable def atGrid := (Raw.of a.code.layout a.entries).obj

theorem atGrid_ok : a.name.val = Obj.map Survey.site (atGrid a) := rfl

theorem recovers : Obj.map index a.name.val = atGrid a := by
  rw [atGrid_ok,Obj.map_map,show index ∘ Survey.site = id from funext site_left,Obj.map_id]

theorem checked : (∃ A : Matrix a b, correct a b A = true) ↔ a.name.val.Res b.name.val := by
  have strip : a.name.val.Res b.name.val ↔ (atGrid a).Res (atGrid b) := by
    constructor
    · intro h
      simpa only [recovers] using h.map index
    · intro h
      rw [atGrid_ok,atGrid_ok]
      exact h.map Survey.site
  rw [strip]
  exact (RationalRead.res_iff (RingEquiv.refl (ZMod p)) a.code.layout b.code.layout
    a.entries b.entries (rel a.code) (rel b.code)
    (rel_iff a.code) (rel_iff b.code)).symm

end ExactPrice.Residue.Room
end
