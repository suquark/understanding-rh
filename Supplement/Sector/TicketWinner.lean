import Supplement.Sector.Readings
import Supplement.Sector.TicketLower

/- Use the amounts printed for the base tests. At a new geometric column
   the default is zero. The first failed weak inequality is determined by
   a comparison of logarithms of positive rationals. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.RationalOnly ExactPrice.Issue

namespace TicketLower

private def rowPass (x : Reading → Amount) : Test Reading → Bool
  | .atom f => (f.calcAt x).le .zero
  | _ => false

variable {n : ℕ} {T : RawCode} {B : Amount}

private theorem passes_iff (x : Reading → Amount) (r : Entry) :
    rowPass x (row n T B r) = true ↔ (row n T B r).holds 0 (read x) := by
  simp only [row,Test.le,rowPass,Amount.le_iff,Amount.val_zero,Lin.correct,Test.holds]
  rfl

def winner (n : ℕ) (T : RawCode) (B : Amount) (q : GroundInput)
    (sol : List Amount) (l : List Entry) : Option Entry :=
  l.find? fun r => !(rowPass (Certificate.answer q sol) (row n T B r))

variable {q : GroundInput}
    {sol : List Amount} {l : List Entry}

theorem new_column (yes : Certificate.check q sol = true) (a : RawCode)
    (fresh : Certificate.name (global a) ∉ Certificate.keys q) :
    (Certificate.answer q sol (global a)).val = 0 := by
  rw [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at yes
  change (Amount.zero.larger (Certificate.value q sol (Certificate.name (global a)))).val = 0
  rw [Certificate.value,List.idxOf_of_notMem fresh,← yes.1]
  simp [Amount.val_larger]

private theorem row_amount (x : Reading → Amount) (r : Entry) :
    rowPass x (row n T B r) = true ↔
      (x (global r.2.1)).val + r.2.2.val ≤
        (r.1:ℝ) * ((x (global T)).val + B.val + 16*n*Real.log 2) := by
  rw [passes_iff,row,Test.le_ok,sub_nonpos]
  simp only [Lin.eval,Lin.eval_log,ExactPrice.read,Rat.cast_natCast,Rat.cast_mul,Rat.cast_ofNat,Nat.cast_ofNat]

/-- One solution, including the additional columns. The same selected
    member beats both bounds before division by its number of copies. -/
def Selected (n : ℕ) (T : RawCode) (B : Amount) (q : GroundInput)
    (sol : List Amount) (l : List Entry) : Prop :=
  let x := Certificate.answer q sol
  (sheet (requests q) q.arithmetic).holds 0 (read x) ∧
  (∀ a, 0 ≤ (x (global a)).val) ∧
  (∀ a, Certificate.name (global a) ∉ Certificate.keys q → (x (global a)).val = 0) ∧
  ∃ r ∈ l, winner n T B q sol l = some r ∧
    (r.1:ℝ) * ((x (global T)).val + B.val + 16*n*Real.log 2) <
      (x (global r.2.1)).val + r.2.2.val ∧
    (r.1:ℝ) * ((x (global T)).val + B.val + 10*n) <
      (x (global r.2.1)).val + r.2.2.val

theorem winner_ok (yes : Certificate.check q sol = true)
    (no : exclude (Test.all (row n T B) l) q = true) : Selected n T B q sol l := by
  let w := (algebraMap ℚ ℂ).rangeRestrictFieldEquiv
  let _ := NumberField.of_ringEquiv ℚ _ w
  have fit := Certificate.confirmed w yes
  have rejects := (exclude_iff w _ _).mp no _ fit
  rw [fits,Test.rename_ok,← Certificate.answer_ok w] at fit
  rw [holdsAt,Test.rename_ok,← Certificate.answer_ok w,Test.all_ok] at rejects
  let x := Certificate.answer q sol
  refine ⟨fit,?_,new_column yes,?_⟩
  · intro a
    change 0 ≤ (Amount.zero.larger (Certificate.fetch q sol (global a))).val
    rw [Amount.val_larger,Amount.val_zero]
    exact le_max_left _ _
  cases found : winner n T B q sol l with
  | none =>
    exfalso
    apply rejects
    intro r hr
    apply (passes_iff ..).mp
    cases h : rowPass x (row n T B r) with
    | false => exact (List.find?_eq_none.mp found r hr (by simp [show Certificate.answer q sol = x from rfl,h])).elim
    | true => rfl
  | some r =>
    have miss := List.find?_some found
    have win : (r.1:ℝ) * ((x (global T)).val + B.val + 16*n*Real.log 2) <
        (x (global r.2.1)).val + r.2.2.val := by
      apply lt_of_not_ge
      intro h
      have pass := (row_amount (n:=n) (T:=T) (B:=B) x r).mpr h
      exact Bool.false_ne_true ((congrArg Bool.not pass).symm.trans miss)
    refine ⟨r,List.mem_of_find?_eq_some found,rfl,win,lt_of_le_of_lt ?_ win⟩
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add_right
    rw [mul_right_comm 16]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg _)

theorem report_winner {pages : ℕ → List Entry}
    (ok : ∀ᶠ k in atTop, checkAt n T B pages k = true) :
    let out := report n T B pages ok
    Selected n T B (prefixAt out.1) out.2.2.1 out.2.1 := by
  obtain ⟨_,_,_,yes,_,no⟩ := report_ok ok
  dsimp only [report] at no
  rw [replay_ok] at no
  exact winner_ok yes (Option.isNone_iff_eq_none.mpr no)

end TicketLower
