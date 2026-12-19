module
public import RH.Certificates.Logarithms.LogBudget

/-! Substitute one set of variable names for another. Elimination can
then use the names themselves as long as their equality is decidable. -/
@[expose] public section
namespace ExactPrice
variable {X Y : Type*}

def Lin.rename (f : X → Y) : Lin X → Lin Y
  | .const a => .const a
  | .var i => .var (f i)
  | .plus u v => .plus (u.rename f) (v.rename f)
  | .mul q u => .mul q (u.rename f)

theorem Lin.rename_eval (f : X → Y) (g : Lin X) (y : Y → ℝ) :
    (g.rename f).eval y = g.eval (y ∘ f) := by
  induction g <;> simp_all [rename,eval]

namespace Test

def rename (f : X → Y) : Test X → Test Y
  | .yes => .yes
  | .no => .no
  | .atom a => .atom (a.rename f)
  | .both a b => .both (a.rename f) (b.rename f)
  | .either a b => .either (a.rename f) (b.rename f)

theorem rename_ok (f : X → Y) (t : Test X) (y : Y → ℝ) (δ : ℝ) :
    (t.rename f).holds δ y ↔ t.holds δ (y ∘ f) := by
  induction t <;> simp_all [rename,holds,Lin.rename_eval]

end Test
end ExactPrice
