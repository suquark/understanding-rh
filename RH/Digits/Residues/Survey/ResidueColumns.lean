module
public import RH.Prices.Places.Columns.OffsetColumns
public import RH.Coefficients.Grading.SectorFamilyView
public import RH.Digits.Residues.Survey.ResidueSample

/-! Reduce the integer column sum in the prescribed coordinate order.
Every occupied place has one preimage because the view separates the
input entries. Unoccupied places contain zero. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue
open RationalOnly Issue RationalRead PriceDescent DigitLabels Offset.Columns NumberField
open PriceDescent.Window

namespace Rows

variable {X : Type} {m : ℕ} (a : Labels X) (read : Fin m → X → ℕ)
  (z : X → ℤ) (q : Fin m → Watch.Grid)

def code := RawMove.relocate (cell a read z) q
def emit (p : ℕ) [Fact p.Prime] := Lift.get p (code a read z q)

variable [Finite X] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem modulo (p : ℕ) :
    modEntries p (code a read z q) = View.push (position a read) (fun x => (z x : ZMod p)) := by
  change _ = View.push (position a read) (Int.castRingHom (ZMod p) ∘ z)
  rw [View.push_hom]
  funext k
  change (((coeff a read z k : ℚ).num : ℤ) : ZMod p) =
    (((View.push (position a read) z k):ℤ):ZMod p)
  rw [as_push]
  simp

variable (V : View Plane X)
    (sh : Offset.Columns.Shows read (Survey.site ∘ q) V) (sep : V.Separates)
include sh sep

theorem printed (live : (fun x => (z x : ZMod p)) ≠ 0) :
    ∃ l : Lift p, emit a read z q p = some l ∧ l.code = code a read z q := by
  have inj := injective a read (Survey.site ∘ q) V sh sep
  have nz : z ≠ 0 := by
    rintro rfl
    exact live (funext fun x => Int.cast_zero)
  have surviving : modEntries p (code a read z q) ≠ 0 := by
    rw [modulo]
    intro h
    apply live
    funext x
    exact (View.push_injective _ inj _ x).symm.trans (congrFun h _)
  let a' : Lift p := ⟨code a read z q,valid a read z inj nz,surviving⟩
  exact ⟨a',(Lift.get_ok _ _).mpr rfl,rfl⟩

omit sh sep in
theorem empty (dead : (fun x => (z x : ZMod p)) = 0) :
    emit a read z q p = none := by
  have h0 : modEntries p (code a read z q) = 0 := by
    rw [modulo,dead]
    funext i
    let := a.census
    simp [View.push_apply]
    rfl
  unfold emit Lift.get
  split
  · rw [dite_eq_right (not_not.mpr h0)]
  · rfl

end Rows
end ExactPrice.Residue
end
