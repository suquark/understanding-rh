module
public import RH.Bounds.Stage.StageResult
public import RH.Digits.Residues.Survey.ResidueJoint

/-! Every comparison on a fixed prime uses a common minimum over lifts.
The same row also gives a candidate for the temperature test. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.CommonRow
open RationalOnly Issue Residue Temperatures
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
    {p : ℕ} [Fact p.Prime] (A : Together p)

def winner (B : ℕ) (x : Reading → Amount) (s : Sweep p) :=
  Sample.pick x s.base (s.level B) (A.pool B) s.margin

def residue (B : ℕ) (x : Reading → Amount) (a : Sample p) :=
  a.best x (A.pool B)

def Won (B : ℕ) (x : Reading → Amount) (s : Sweep p) :=
  ∃ a, winner A B x s = some a ∧ a ∈ s.level B ∧
      s.base.eval (read x) < (a.factor:ℝ) * (residue A B x a).val +
        a.shift.val + 5*s.margin.val ∧
      ∀ b ∈ A.pool B, a.name = b.name →
        (residue A B x a).val ≤ (b.ceiling x).val

theorem wins {B N : ℕ} (ok : A.check B N = true) {y} {x : Reading → Amount}
    (sat : fits w (prefixAt N) y)
    (same : read x = Claim.old w (response y)) (s : Sweep p) (hs : s ∈ A.jobs) :
    Won A B x s := by
  have pass := List.all_eq_true.mp ok s hs
  have good : ¬ (Sample.alarm s.base s.margin (s.level B) (A.pool B)).holds 0
      (read x) := by
    have yes := (exclude_iff w _ _).mp pass _ sat
    rw [holdsAt,Test.rename_ok] at yes
    rw [same]
    exact yes
  obtain ⟨a,r,h,v⟩ := Sample.wins _ _ _ _ _ (A.covers hs _) good
  rw [Sample.gain,Amount.val_add,Amount.val_scale] at v
  exact ⟨a,r,h,v,fun b hb e => Sample.below x a b hb e⟩

end ExactPrice.CommonRow
end
