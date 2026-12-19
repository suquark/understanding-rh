module
public import RH.Certificates.Elimination.CoverTest
public import RH.Prices.Derivation.Joint
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Filter.Finite
public import RH.Prices.Places.Family.P13Table
import Mathlib.Tactic.Ring

/-! Encode the actual five global tests and six local tests.
The global variables are expressed here in natural logarithm units. -/
@[expose] public section
namespace ExactPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
variable {X A I : Type*}

def coin (p : ℕ) (k : ℤ) : Lin X := (Lin.log p).mul k

def prime (H P : A → X) (p : ℕ) : LocalTest A → Test X
  | .one a => .eq (.var (P a)) .zero
  | .bounds a k => .both (.le (coin p k) (.var (P a)))
      (.le (.var (P a)) ((Lin.var (H a)).plus (coin p k)))
  | .product a b c => .eq (.var (P c)) ((Lin.var (P a)).plus (.var (P b)))
  | .scalar a b k => .eq (.var (P b)) ((coin p k).plus (.var (P a)))
  | .kernel a b => .le (.var (P b)) (.var (P a))
  | .binary a b c s => .either
      (.le (.var (P c)) ((Lin.var (P a)).plus (.var (H s))))
      (.le (.var (P c)) ((Lin.var (P b)).plus (.var (H s))))

theorem prime_ok (H P : A → X) (p : ℕ) (t : LocalTest A) (x : X → ℝ) (δ : ℝ) :
    (prime H P p t).holds δ x ↔ t.loss p (x ∘ H) (x ∘ P) ≤ δ := by
  cases t <;> simp only [prime,LocalTest.loss,Function.comp_apply,coin,Test.holds,
    Test.eq_ok,Test.le_ok,Lin.eval_zero,Lin.eval_log,Lin.eval,Rat.cast_intCast,max_le_iff]
  rw [sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add,← max_add_add_right,
    ← max_add_add_left,le_max_iff]

end ExactPrice
