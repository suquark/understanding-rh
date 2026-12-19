module
public import RH.Supplement.Certificates.Elimination.QuoteNamed
public import RH.Digits.Residues.Costs.ResidueCeiling

/-! Substitute the printed ground prices and solve on the remaining
residue tensor columns. The solver works with rational powers of positive
rationals; no evaluation of real logarithms enters the search. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue

section Substitute
variable {X Y : Type} (x : X → Amount)

def pin : Lin (X ⊕ Y) → Lin Y
  | .var (.inl i) => .const (x i)
  | .var (.inr j) => .var j
  | .const c => .const c
  | .plus f g => .plus (pin f) (pin g)
  | .mul q f => .mul q (pin f)

theorem pin_ok (y : Y → ℝ) (f : Lin (X ⊕ Y)) :
    (pin x f).eval y = f.eval (Sum.elim (read x) y) := by
  induction f with
  | var i => cases i <;> rfl
  | const a => rfl
  | plus f g hf hg => rw [pin,Lin.eval,hf,hg,Lin.eval]
  | mul q f hf => rw [pin,Lin.eval,hf,Lin.eval]

def specialize : Test (X ⊕ Y) → Test Y
  | .yes => .yes
  | .no => .no
  | .atom f => .atom (pin x f)
  | .both s t => .both (specialize s) (specialize t)
  | .either s t => .either (specialize s) (specialize t)

theorem specialize_ok (y : Y → ℝ) (t : Test (X ⊕ Y)) :
    (specialize x t).holds 0 y ↔ t.holds 0 (Sum.elim (read x) y) := by
  induction t <;> simp_all only [specialize,Test.holds,pin_ok]

def loosen (a : Amount) : Test X → Test X
  | .yes => .yes
  | .no => .no
  | .atom f => .atom (f.minus (.const a))
  | .both s t => .both (loosen a s) (loosen a t)
  | .either s t => .either (loosen a s) (loosen a t)

theorem loosen_ok (a : Amount) (z : X → ℝ) (δ : ℝ) (t : Test X) :
    (loosen a t).holds δ z ↔ t.holds (δ+a.val) z := by
  induction t <;> simp_all only [loosen,Test.holds,Lin.eval_minus,Lin.eval,sub_le_iff_le_add]

end Substitute

variable {p : ℕ} [Fact p.Prime]
abbrev Request (p : ℕ) := Test (Reading ⊕ Lift p)
variable (t : Request p) (a : Amount)

local instance : DecidableEq Reading := Encodable.decidableEqOfEncodable _

def reject := Elimination.bad id Lift.column (loosen a t)

def problem (x : Reading → Amount) :=
  specialize x (Elimination.named id Lift.column (loosen a t))

def assign (x : Reading → Amount) (b : Lift p) :=
  (problem t a x).output b.column

theorem identical (x : Reading → Amount) {b c : Lift p} (h : b.name = c.name) :
    assign t a x b = assign t a x c :=
  congrArg (problem t a x).output (Quotient.sound (s:=Lift.orbit p) ((Lift.same_iff b c).mpr h))

theorem paid (x : Reading → Amount) (ok : ¬ (reject t a).holds 0 (read x)) :
    t.holds a.val (Sum.elim (read x) (read (assign t a x))) := by
  obtain ⟨y,hy⟩ := Elimination.extends_row
    (t:=Elimination.named id Lift.column (loosen a t)) ok
  have h : (problem t a x).holds 0 (read y) := (specialize_ok ..).mpr hy
  obtain ⟨z,found,live⟩ := Test.finds (problem t a x)
    (fun δ hd => ⟨read y,Test.mono _ _ h hd.le⟩)
  have e := (specialize_ok x (read z) (Elimination.named id Lift.column (loosen a t))).mp live
  rw [Elimination.named_ok,loosen_ok,zero_add] at e
  change t.holds a.val (Sum.elim (read x) (read (problem t a x).output ∘ Lift.column))
  rw [Test.output,found]
  exact e

end ExactPrice.Residue.Room
end
