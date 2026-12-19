module
public import RH.Digits.Residues.Costs.ResidueRaw
public import RH.Certificates.Detection.RationalDetector
public import RH.Digits.Residues.Survey.ResidueBase
import Mathlib.Tactic.Linarith

/-! A sample uses 1/n times a shared residue reading, plus its own
shift. To beat a target it must beat it with every upper bound from
a lift of the same residue tensor. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue
open RationalOnly Issue

open PriceDescent
structure Sample (p : ℕ) where
  lift : Lift p
  n : ℕ
  pos : 0 < n
  shift : Amount

namespace Sample
variable {p : ℕ} [Fact p.Prime]
def factor (a : Sample p) : ℚ := 1/a.n

noncomputable def name (a : Sample p) := a.lift.name

noncomputable def net (a : Sample p) (J : Live (ZMod p) Plane → ℝ) :=
  (a.factor:ℝ) * J a.name + a.shift.val

def cost (a : Sample p) (b : Lift p) : Lin Reading :=
  .plus (.mul a.factor (.var (Issue.global b.code))) (.const a.shift)

def low (f : Lin Reading) (r : Amount) (a b : Sample p) : Test Reading :=
  if a.lift.same b.lift then .le ((a.cost b.lift).plus (.mul 5 (.const r))) f else .no

/-- Only entries of l may win. Every lift in pool can lower their score. -/
def alarm (f : Lin Reading) (r : Amount) (l pool : List (Sample p)) :=
  Test.all (fun a => Test.any (low f r a) pool) l

theorem clear (f : Lin Reading) (r : Amount) (l pool : List (Sample p)) (u : Reading → ℝ) :
    ¬ (alarm f r l pool).holds 0 u ↔
      ∃ a ∈ l, ∀ b ∈ pool, a.name = b.name →
        f.eval u < (a.cost b.lift).eval u + 5*r.val := by
  have e (a b : Sample p) :
      ¬ (low f r a b).holds 0 u ↔
        (a.name = b.name → f.eval u < (a.cost b.lift).eval u + 5*r.val) := by
    unfold low
    split
    next h =>
      rw [Test.le_ok,Lin.eval,Lin.eval,Lin.eval,sub_nonpos,not_le]
      have same : a.name = b.name := (Lift.same_iff ..).mp h
      simp only [same,forall_const,Rat.cast_ofNat]
    next h =>
      have diff : a.name ≠ b.name := fun y => h ((Lift.same_iff ..).mpr y)
      simp [Test.holds,diff]
  simp only [alarm,Test.all_ok,Test.any_ok,not_forall,exists_prop,not_exists,not_and,e]

variable {K : Subfield ℂ} [NumberField K]

omit [Fact p.Prime] in
theorem ft (a : Sample p) : 0 < (a.factor : ℝ) ∧ (a.factor:ℝ) ≤ 1 := by
  have h : (1:ℝ) ≤ a.n := by exact_mod_cast a.pos
  simp [factor, one_div, inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h]

omit [Fact p.Prime] in
theorem amount (w : ℚ ≃+* K) (x : Unified.Row K) (a : Sample p) (b : Lift p) :
    (a.cost b).eval (Claim.old w x) =
      (a.factor:ℝ) * x.H (RationalRead.seen w b.code) + a.shift.val := rfl

end Sample
end ExactPrice.Residue
end
