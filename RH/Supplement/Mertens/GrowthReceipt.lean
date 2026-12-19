import RH.IntegerTest.LogBounds.GrowthTicket
import RH.IntegerTest.Rows.Checked

/-! At the ordinary scale the verifier gets two integers and a precision.
It visits all legal interval tables, with no search for real numbers. -/
namespace ResidueGrowth.Ordinary
variable (J A : ℕ)

def accepts (n : ℕ) : Bool :=
  let b := base J A
  Grid.verify A 1000003 b (b^J) (start J A) n

def witness (hj : 100000 ≤ J) (ha : 0 < A) : ℕ :=
  Grid.certify (checked_from_tables hj ha)

theorem witness_spec (hj : 100000 ≤ J) (ha : 0 < A) :
    accepts J A (witness J A hj ha) = true ∧
      ∀ n < witness J A hj ha, accepts J A n = false :=
  Grid.certified (checked_from_tables hj ha)

theorem from_receipts
    (hit : ∀ J, 100000 ≤ J → ∀ A, 0 < A → ∃ n, accepts J A n = true) :
    Small 1000003 base := by
  intro j hj a ha b m H test L I data
  obtain ⟨n,ok⟩ := hit j hj a ha
  exact Grid.recover (Grid.verify_sound ok) (by decide) rfl test data

theorem strict_small : Small 1000003 base :=
  from_receipts fun j hj a ha => ⟨_,(witness_spec j a hj ha).1⟩

end ResidueGrowth.Ordinary
