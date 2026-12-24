-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Elimination.CoverTest
public import RH.Prices.Derivation.Global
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

/-- Only the global entry changes units. Its column name stays the same. -/
def globalAt (rate : ℚ) (a : X) : Lin X := .mul rate⁻¹ (.var a)

theorem globalAt_eval (rate : ℚ) (a : X) (x : X → ℝ) :
    (globalAt rate a).eval x = x a / (rate:ℝ) := by
  rw [globalAt, Lin.eval, Lin.eval, Rat.cast_inv, inv_mul_eq_div]

def prime (rate : ℚ) (H P : A → X) (p : ℕ) : LocalTest A → Test X
  | .one a => .eq (.var (P a)) .zero
  | .bounds a k => .both (.le (coin p k) (.var (P a)))
      (.le (.var (P a)) ((globalAt rate (H a)).plus (coin p k)))
  | .product a b c => .eq (.var (P c)) ((Lin.var (P a)).plus (.var (P b)))
  | .scalar a b k => .eq (.var (P b)) ((coin p k).plus (.var (P a)))
  | .kernel a b => .le (.var (P b)) (.var (P a))
  | .binary a b c s => .either
      (.le (.var (P c)) ((Lin.var (P a)).plus (.var (P s))))
      (.le (.var (P c)) ((Lin.var (P b)).plus (.var (P s))))

theorem prime_ok (rate : ℚ) (H P : A → X) (p : ℕ) (t : LocalTest A) (x : X → ℝ) (δ : ℝ) :
    (prime rate H P p t).holds δ x ↔ t.loss p (fun a => x (H a) / (rate:ℝ)) (x ∘ P) ≤ δ := by
  cases t <;> simp only [prime,LocalTest.loss,Function.comp_apply,coin,Test.holds,
    Test.eq_ok,Test.le_ok,Lin.eval_zero,Lin.eval_log,globalAt_eval,Lin.eval,Rat.cast_intCast,max_le_iff]
  rw [sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add,← max_add_add_right,
    ← max_add_add_left,le_max_iff]

end ExactPrice
