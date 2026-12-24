module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Vector.Basic
import Mathlib.Tactic.Ring

/-! Reversible integer row and column operations. The certificate
stores the two maps in each direction. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
open Matrix
variable {n : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Realise a computed matrix once. Repeatedly evaluating entries of a
long product as nested functions would repeat all previous divisions. -/
@[noinline] def rowsOf (A : Sq n) : List.Vector (List.Vector ℤ n) n :=
  List.Vector.ofFn fun i => List.Vector.ofFn (A i)

@[noinline] def tabulated (rows : List.Vector (List.Vector ℤ n) n) : Sq n :=
  Matrix.of fun i j => (rows.get i).get j

local notation "cache(" A ")" => tabulated (rowsOf A)

@[simp] lemma stored (A : Sq n) : cache(A) = A := by
  ext i j
  simp [tabulated,rowsOf]

structure Change (A : Sq n) where
  now : Sq n
  left : Sq n
  right : Sq n
  undoL : Sq n
  undoR : Sq n
  forward : left * A * right = now
  backward : undoL * now * undoR = A

variable {A : Sq n}

def Change.id (A : Sq n) : Change A :=
  ⟨A,1,1,1,1,by simp,by simp⟩

def Change.next (a : Change A) (b : Change a.now) : Change A where
  now := b.now
  left := cache(b.left * a.left)
  right := cache(a.right * b.right)
  undoL := cache(a.undoL * b.undoL)
  undoR := cache(b.undoR * a.undoR)
  forward := by
    rw [stored,stored,← Matrix.mul_assoc _ a.right b.right, Matrix.mul_assoc b.left a.left,
      Matrix.mul_assoc b.left, a.forward, b.forward]
  backward := by
    rw [stored,stored,← Matrix.mul_assoc _ b.undoR a.undoR, Matrix.mul_assoc a.undoL b.undoL,
      Matrix.mul_assoc a.undoL,b.backward,a.backward]

def Change.transpose (a : Change Aᵀ) : Change A where
  now := a.nowᵀ
  left := a.rightᵀ
  right := a.leftᵀ
  undoL := a.undoRᵀ
  undoR := a.undoLᵀ
  forward := by
    simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
      using congrArg Matrix.transpose a.forward
  backward := by
    simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
      using congrArg Matrix.transpose a.backward

/-- Exchange two rows. -/
def perm (i j : Fin n) : Sq n :=
  Matrix.of fun x y => if Equiv.swap i j x = y then 1 else 0

lemma perm_mul (A : Sq n) (i j x y : Fin n) :
    (perm i j * A) x y = A (Equiv.swap i j x) y := by
  simp [perm,Matrix.mul_apply,ite_mul]

def exchange (A : Sq n) (i j : Fin n) : Change A where
  now := perm i j * A
  left := perm i j
  right := 1
  undoL := perm i j
  undoR := 1
  forward := Matrix.mul_one _
  backward := by
    rw [Matrix.mul_one]
    ext x y
    rw [perm_mul,perm_mul,Equiv.swap_apply_self]

/-- Subtract a multiple of row k from each row. -/
def shear (k : Fin n) (f : Fin n → ℤ) : Sq n :=
  1 - Matrix.of fun i j => if k = j then f i else 0

lemma shear_mul (A : Sq n) (k i j : Fin n) (f : Fin n → ℤ) :
    (shear k f * A) i j = A i j - f i * A k j := by
  unfold shear
  rw [Matrix.sub_mul,Matrix.one_mul]
  simp [Matrix.mul_apply,ite_mul]

def subtract (A : Sq n) (k : Fin n) (f : Fin n → ℤ) (h : f k = 0) : Change A where
  now := cache(shear k f * A)
  left := shear k f
  right := 1
  undoL := shear k (-f)
  undoR := 1
  forward := by rw [Matrix.mul_one,stored]
  backward := by
    rw [Matrix.mul_one,stored]
    ext i j
    rw [shear_mul,shear_mul,shear_mul,h]
    simp only [Pi.neg_apply,zero_mul,sub_zero]
    ring

/-- Making a column of remainders leaves the pivot row unchanged.
Division by zero is harmless here: it leaves the column unchanged. -/
def reduceCol (A : Sq n) (k : Fin n) : Change A :=
  subtract A k (fun i => if i = k then 0 else A i k / A k k) (by simp)

lemma reduceCol_apply (A : Sq n) (k i j : Fin n) :
    (reduceCol A k).now i j = A i j - (if i = k then 0 else A i k / A k k) * A k j := by
  unfold reduceCol subtract
  simp only [stored, shear_mul]

lemma reduceCol_row (A : Sq n) (k j : Fin n) :
    (reduceCol A k).now k j = A k j := by simp [reduceCol_apply]

lemma reduceCol_rem (A : Sq n) {k i : Fin n} (hi : i ≠ k) :
    (reduceCol A k).now i k = A i k % A k k := by
  rw [reduceCol_apply,ite_eq_right hi,mul_comm]
  exact sub_eq_of_eq_add (Int.emod_add_mul_ediv _ _).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
end
