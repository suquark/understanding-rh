import RH.Digits.Parameters.OneParameters

/-! Integer binomial weights, labels and finite split operations. -/

namespace UniformDigits.OneCompute

open Finset OnePolynomial

abbrev Row := List ℤ

def read (v : Row) (a : ℕ) : ℤ := v[a]?.getD 0

def tab (n : ℕ) (f : ℕ → ℤ) : Row := (List.range (n+1)).map f

theorem read_tab (n : ℕ) (f : ℕ → ℤ) (a : ℕ) :
    read (tab n f) a = if a ≤ n then f a else 0 := by
  unfold read tab
  rw [List.getElem?_map]
  split
  · rename_i h
    rw [List.getElem?_range (Nat.lt_succ_of_le h)]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

/-- Avoid recursive expansion of Pascal's triangle in the evaluator. -/
def choose (n a : ℕ) : ℤ :=
  if a ≤ n then (n.factorial / (a.factorial * (n-a).factorial) : ℕ) else 0

theorem choose_eq (n a : ℕ) : choose n a = (n.choose a : ℤ) := by
  unfold choose
  split
  · rw [Nat.choose_eq_factorial_div_factorial ‹_›]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- All coefficients in one table, from the high-degree part of a
single binomial expansion. A missing entry is zero. -/
def weights (m h : ℕ) : Row :=
  tab (r m h) fun n => choose (r m h) n *
    ∑ a ∈ Ico (K m h) (n+1), choose n a * (-1)^(n-a)

theorem weights_eq (m h n : ℕ) (hn : n ≤ r m h) :
    read (weights m h) n = b m h n := by
  simp only [weights, read_tab, ite_eq_left hn, choose_eq, b_formula m h n hn]

/-- The original operands are bits. A is the label on the left bit.
Entry n−1 of the list is the single nonnegative first piece in row n.
Missing entries give zero. Row zero is fixed by y. -/
structure Input where
  left : Bool
  right : Bool
  A : ℕ
  pieces : List ℕ
  deriving Repr

def Input.x (w : Input) : ℤ := if w.left then 1 else 0

def Input.y (w : Input) : ℤ := if w.right then 1 else 0

theorem Input.is_bit (w : Input) : w.x = 0 ∨ w.x = 1 := by
  unfold Input.x
  split <;> simp

def Input.pick (w : Input) (n : ℕ) : ℕ := w.pieces[n]?.getD 0

/-- For an input v with bound T and parameter L, the first part
is one of 0,…,2TL−1. The second part can be negative. -/
def cut (v : ℤ) (u : ℕ) : ℤ × ℤ := (u, v-u)

abbrev Legal (v : ℤ) (u T L : ℕ) : Prop :=
  0 < T ∧ 0 < L ∧ v.natAbs ≤ T ∧ u < 2*T*L

theorem cut_legal {v : ℤ} {u T L : ℕ} (h : Legal v u T L) :
    (cut v u).1 + (cut v u).2 = v ∧ 0 ≤ (cut v u).1 ∧
    (cut v u).1.natAbs ≤ 3*T*L ∧ (cut v u).2.natAbs ≤ 3*T*L := by
  obtain ⟨_, hL, hv, hu⟩ := h
  have ht := Nat.le_mul_of_pos_right T hL
  rw [Nat.mul_assoc] at hu
  simp only [cut, Nat.mul_assoc]
  omega

/-- For xy, root and left are the first pieces at β and α.
For the correction the β choice is in the final row, so only left is used here. -/
structure Cuts where
  root : ℕ
  left : ℕ
  deriving Repr, DecidableEq

abbrev Fan := List Cuts

def picks (split : Fan) (a : ℕ) : Cuts := split[a]?.getD ⟨0,0⟩

structure Answer where
  allCoeffs : Row
  f : ℤ
  e : ℤ
  z : ℤ
  deriving Repr, DecidableEq

/-- Both sides receive the same integer. The multiplicity test takes
its ring image, and the recovery calculation uses its residue. -/
def signal (v : OneParameters.Input) {I : Type*} (w : I → Input) (i : I) : ℤ :=
  (v.Γ:ℤ) * (w i).x + (w i).A

end UniformDigits.OneCompute
