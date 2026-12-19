module
public import RH.Supplement.Certificates.Elimination.QuoteBlock
public import RH.Certificates.Detection.RationalDetector

/-! Project an extension test using its actual finite column names.
Ground names remain rational readings throughout. -/
@[expose] public section
namespace ExactPrice.Elimination
open Issue
open scoped Certified.RationalRead.Sparse

variable {X : Type*} {Y : Type*} {B : Type*} [DecidableEq B]
local instance : DecidableEq Reading := Encodable.decidableEqOfEncodable _

variable (a : X → Reading) (b : Y → B) (t : Test (X ⊕ Y))
def named := t.rename (Sum.map a b)
def bad : Test Reading := obstruction (named a b t)

omit [DecidableEq B] in
theorem named_ok (w : Reading → ℝ) (z : B → ℝ) (δ : ℝ) :
    (named a b t).holds δ (Sum.elim w z) ↔ t.holds δ (Sum.elim (w ∘ a) (z ∘ b)) := by
  rw [named,Test.rename_ok]
  have eq : Sum.elim w z ∘ Sum.map a b = Sum.elim (w ∘ a) (z ∘ b) := by
    funext i
    cases i <;> rfl
  rw [eq]

theorem live {w : Reading → ℝ} {y : B → ℝ} {δ : ℝ} (hd : δ < 0)
    (ok : t.holds δ (Sum.elim (w ∘ a) (y ∘ b))) :
    ¬ (bad a b t).holds 0 w :=
  strict hd ((named_ok ..).mpr ok)

theorem recover {w : Reading → Amount}
    (ok : ¬ (bad a b t).holds 0 (read w)) :
    ∃ y : B → Amount, t.holds 0 (Sum.elim (read w ∘ a) (read y ∘ b)) := by
  obtain ⟨z,yes⟩ := extends_row (t:=named a b t) ok
  exact ⟨z,(named_ok ..).mp yes⟩

end ExactPrice.Elimination
end
