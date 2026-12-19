module
public import RH.Supplement.Residues.Extension.LiftCoherence
public import RH.Supplement.Residues.Extension.LiftTolerance

/-! A table computed before any query. It can be evaluated on arbitrary
integral lifts and on globally renamed copies of those lifts. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open Certified.RationalRead

variable {p : ℕ} [Fact p.Prime]

/-- None has the meaning minus infinity on integral inputs. -/
def reduce (v : Lift p → Amount) (c : RawCode) : Option Amount :=
  (Lift.get p c).map v

theorem present (v : Lift p → Amount) (b : Lift p) :
    reduce v b.code = some (v b) := by
  rw [reduce,(Lift.get_ok _ _).mpr rfl]
  rfl

theorem absent (v : Lift p → Amount) (c : RawCode)
    (int : ∀ i, c.coeff i = (c.coeff i).num) :
    reduce v c = none ↔ modEntries p c = 0 := by
  constructor
  · intro h
    by_contra live
    have e : reduce v c = some _ := present v (ofIntegral live int)
    rw [h] at e
    contradiction
  · intro dead
    simp [reduce,Lift.get,dead]

def uniform (v : Lift p → Amount) : Prop :=
  ∀ a b, a.name = b.name → v a = v b

theorem rename_ok (v : Lift p → Amount) (u : uniform v) {c d : RawCode}
    (e : c.equal d = true) : reduce v c = reduce v d := by
  have fwd (a b : RawCode) (eq : a.equal b = true) {x}
      (h : reduce v a = some x) : reduce v b = some x := by
    obtain ⟨r,k,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(Lift.get_ok ..).mp k] at eq
    obtain ⟨s,rfl,h⟩ := rename r b eq
    rw [present,u r s h]
  have symm := (d.equal_iff c (RingEquiv.refl ℚ)).mpr
    ((c.equal_iff d (RingEquiv.refl ℚ)).mp e).symm
  cases h : reduce v c with
  | some x => exact (fwd c d e h).symm
  | none =>
    cases h' : reduce v d with
    | none => rfl
    | some x => exact h.symm.trans (fwd d c symm h')

/-- Increase a global charge only when an as-yet unrequested lift needs it.
Requested columns already satisfy these caps. -/
def raise (v : Lift p → Amount) (x : Reading → Amount) : Reading → Amount
  | .inl c => match reduce v c with
    | some b => (x (.inl c)).larger b
    | none => x (.inl c)
  | .inr j => x (.inr j)

theorem all_lifts (v : Lift p → Amount) (x : Reading → Amount) (b : Lift p) :
    (v b).val ≤ (raise v x (.inl b.code)).val := by
  simp [raise,present,Amount.val_larger]

theorem keeps (v : Lift p → Amount) (x : Reading → Amount) (i : Reading) :
    (x i).val ≤ (raise v x i).val := by
  cases i with
  | inl c =>
    rw [raise]
    cases reduce v c <;> simp [Amount.val_larger]
  | inr j => exact le_rfl

theorem respects (v : Lift p → Amount) (u : uniform v)
    (x : Reading → Amount) {c d : RawCode} (e : c.equal d = true)
    (hx : x (.inl c) = x (.inl d)) :
    raise v x (.inl c) = raise v x (.inl d) := by
  rw [raise,raise,rename_ok v u e,hx]

end ExactPrice.Residue.Room
end
