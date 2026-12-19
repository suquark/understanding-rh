module
public import RH.Certificates.Logarithms.AlgebraicLog
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-! Affine functions with rational slopes and constants of the form
log q / d. Each occurrence of a variable is a numbered coordinate. -/
@[expose] public section
namespace ExactPrice
inductive Lin (X : Type*) where
  | var (i : X)
  | const (a : Amount)
  | plus (f g : Lin X)
  | mul (q : ℚ) (f : Lin X)

namespace Lin
variable {X : Type*}

def minus (f g : Lin X) : Lin X := f.plus (g.mul (-1))
def neg (f : Lin X) : Lin X := f.mul (-1)
def log (n : ℕ) : Lin X := .const (.ofNat n)
def zero : Lin X := .const .zero

def vars : Lin X → List X
  | .var i => [i]
  | .const _ => []
  | .plus f g => f.vars ++ g.vars
  | .mul _ f => f.vars

def calcAt (u : X → Amount) : Lin X → Amount
  | .var i => u i
  | .const a => a
  | .plus f g => (f.calcAt u).add (g.calcAt u)
  | .mul q f => (f.calcAt u).scale q

noncomputable def eval (x : X → ℝ) : Lin X → ℝ
  | .var i => x i
  | .const a => a.val
  | .plus f g => f.eval x + g.eval x
  | .mul q f => (q:ℝ) * f.eval x

@[simp] theorem eval_minus (x : X → ℝ) (f g : Lin X) :
    (f.minus g).eval x = f.eval x - g.eval x := by
  simp [minus,eval,sub_eq_add_neg]

@[simp] theorem eval_neg (x : X → ℝ) (f : Lin X) :
    f.neg.eval x = -f.eval x := by simp [neg,eval]

@[simp] theorem eval_log (x : X → ℝ) (n : ℕ) :
    (log n).eval x = Real.log n := by simp [log,eval]

@[simp] theorem eval_zero (x : X → ℝ) : zero.eval x = 0 := by simp [zero,eval]

theorem correct (f : Lin X) (u : X → Amount) :
    (f.calcAt u).val = f.eval (fun i => (u i).val) := by
  induction f <;> simp_all [calcAt,eval]

theorem congr (f : Lin X) {x y : X → ℝ} (e : ∀ i ∈ f.vars, x i = y i) :
    f.eval x = f.eval y := by
  induction f with
  | const => rfl
  | var i => exact e i (by simp [vars])
  | plus f g a b =>
    rw [eval,eval,a (fun i h => e i (by simp [vars,h])),b (fun i h => e i (by simp [vars,h]))]
  | mul q f a => rw [eval,eval,a e]

variable [DecidableEq X]
def slope (i : X) : Lin X → ℚ
  | .var j => if j = i then 1 else 0
  | .const _ => 0
  | .plus f g => f.slope i + g.slope i
  | .mul q f => q * f.slope i

theorem change (f : Lin X) (i : X) (x : X → ℝ) (t : ℝ) :
    f.eval (Function.update x i t) = f.eval x + (f.slope i:ℝ) * (t - x i) := by
  induction f with
  | var j =>
    by_cases e : j = i
    · subst j; simp [eval,slope]
    · simp [eval,slope,e]
  | const => simp [eval,slope]
  | plus f g a b => simp only [eval,slope,a,b,Rat.cast_add]; ring
  | mul q f a => simp only [eval,slope,a,Rat.cast_mul]; ring

end Lin
end ExactPrice
