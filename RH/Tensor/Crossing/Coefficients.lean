module
public import RH.Tensor.Crossing.Form
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sum.Order

/-! Each side of a cut is read by its integer coefficients. All products use finite splits of exponents. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing
open Finset MvPolynomial
variable {N : ℕ}

namespace Cut

abbrev Data (N : ℕ) := (Side N →₀ ℕ) → ℕ → ℤ
def unit : Data N := fun a k => if a = 0 ∧ k = 0 then 1 else 0
def param : Data N := fun a k => if 0 = a ∧ 1 = k then 1 else 0
def dot (i : Side N) (m j : ℕ) : Data N := fun a k =>
  if Direct.pack (fun t => if i=t then j else 0) = a ∧ k = m*j then 1 else 0
def cell (i : Side N) : Data N := dot i 0 1

def times (u v : Data N) : Data N := fun a k =>
  ∑ x ∈ (if a = 0 then {(0,0)} else Direct.diag a), ∑ y ∈ antidiagonal k,
    let c := u x.1 y.1
    if c = 0 then 0 else c * v x.2 y.2

variable {I : Type}

def multiply [LinearOrder I] (s : Finset I) (f : I → Data N) : Data N :=
  ((s.sort (· ≤ ·)).map f).foldr times unit

def power (u : Data N) (h : ℕ) : Data N := (List.replicate h u).foldr times unit

noncomputable def read (P : Wing N) : Data N := fun a k => (P.coeff a).coeff k

theorem read_one : read (1 : Wing N) = unit := by
  funext a k
  rw [read,coeff_one]
  by_cases h : a = 0
  · subst a; simp [unit,Polynomial.coeff_one]
  · simp [unit,h,Ne.symm h]

theorem read_z : read (z : Wing N) = param := by
  funext a k
  rw [read,z,coeff_C]
  by_cases h : 0 = a
  · simp [param,h,Polynomial.coeff_X]
  · simp [param,h]

theorem read_dot (i : Side N) (m j : ℕ) : read ((z^m * X i : Wing N)^j) = dot i m j := by
  funext a k
  have e : Direct.pack (fun t => if i=t then j else 0) = Finsupp.single i j := by
    ext t
    simp only [Direct.pack_apply,Finsupp.single_apply]
  rw [read,dot,e,mul_pow,← pow_mul,z,← map_pow,coeff_C_mul,X_pow_eq_monomial,coeff_monomial]
  by_cases h : Finsupp.single i j = a
  · simp [h,Polynomial.coeff_X_pow]
  · simp [h]

theorem read_X (i : Side N) : read (X i : Wing N) = cell i := by
  simpa only [cell,pow_zero,one_mul,pow_one] using read_dot i 0 1

variable (p q : Wing N)

theorem read_mul : read (p*q) = times (read p) (read q) := by
  funext a k
  have d : (if a = 0 then {(0,0)} else Direct.diag a) = antidiagonal a := by
    by_cases h : a = 0
    · simp [h]
    · simp [h,Direct.diag_eq]
  rw [read,times,d,coeff_mul,Polynomial.finsetSum_coeff]
  simp only [read,Polynomial.coeff_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : (p.coeff x.1).coeff y.1 = 0 <;> simp [h]

theorem read_neg : read (-p) = -read p := by
  funext a k
  simp only [read,coeff_neg,Polynomial.coeff_neg,Pi.neg_apply]

theorem read_add : read (p+q) = read p + read q := by
  funext a k
  simp only [read,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]

theorem read_sub : read (p-q) = read p - read q := by
  funext a k
  simp only [read,coeff_sub,Polynomial.coeff_sub,Pi.sub_apply]

theorem read_sum (s : Finset I) (f : I → Wing N) :
    read (∑ i ∈ s, f i) = ∑ i ∈ s, read (f i) := by
  funext a k
  simp only [read,coeff_sum,Polynomial.finsetSum_coeff,Finset.sum_apply]

theorem read_fold (l : List (Wing N)) :
    read l.prod = (l.map read).foldr times unit := by
  induction l with
  | nil => exact read_one
  | cons i l ih => rw [List.prod_cons,read_mul,ih]; rfl

theorem read_power (h : ℕ) : read (p^h) = power (read p) h := by
  simpa only [power,List.prod_replicate,List.map_replicate] using
    read_fold (List.replicate h p)

theorem read_prod [LinearOrder I] (s : Finset I) (f : I → Wing N) :
    read (∏ i ∈ s, f i) = multiply s (fun i => read (f i)) := by
  have h := read_fold ((s.sort (· ≤ ·)).map f)
  rw [← List.prod_toFinset f (s.sort_nodup _),sort_toFinset,List.map_map] at h
  exact h

def top : Side N → Data N
  | .inl _ => unit
  | .inr j => unit - times param (cell (.inr j))

def bottom : Side N → Data N
  | .inl j => cell (.inl j)
  | .inr j => unit - cell (.inr j)

def fixData (f : Fin N → Side N) : Data N :=
  let line := fun (i : Side N) (m : ℕ) => ∑ j ∈ range (N+1), dot i m j
  power (multiply univ fun i => times (line (f i) 0) (line (f i) 1)) N

def insideData (N : ℕ) : Data N :=
  let blockD := multiply univ fun i : Fin N => multiply univ fun j : Fin N =>
    let u := cell (Sum.inl i : Side N)
    let v := cell (Sum.inr j : Side N)
    unit - u - v + times param (times u v)
  times blockD (times (fixData Sum.inl) (fixData Sum.inr))

local instance : LinearOrder (Side N) :=
  LinearOrder.lift' (toLex : _ → Fin N ⊕ₗ Fin N) toLex.injective

def layerData (N k : ℕ) : Data N :=
  ∑ A : Finset (Side N) with A.card = k,
    times (multiply A (fun i => -bottom i)) (multiply Aᶜ top)

def rowData (N : ℕ) (p : State) : Data N :=
  times (multiply p.support (fun i => power (layerData N (i+1)) (p i)))
    (power (layerData N 0) (Fintype.card (Side N) - ∑ i ∈ p.support, p i))

def colData (N : ℕ) (p : State) : Data N :=
  ∑ u : Side N → Fin (Fintype.card (Side N)+1) with profile u = p,
    multiply univ fun j => times (power (bottom j) (u j).val)
      (power (top j) (Fintype.card (Side N) - (u j).val))

theorem read_top (i : Side N) : read (r i) = top i := by
  cases i <;> simp only [r,top,read_one,read_sub,read_mul,read_z,read_X]

theorem read_bottom (i : Side N) : read (s i) = bottom i := by
  cases i <;> simp only [s,bottom,read_one,read_sub,read_X]

theorem read_inside : read (inside N) = insideData N := by
  have line (i : Side N) (m : ℕ) :
      read (series N (z^m * X i)) = ∑ j ∈ range (N+1), dot i m j := by
    rw [series, read_sum]
    simp only [read_dot]
  simp only [inside,block,first,insideData,fix,fixData,read_power,read_prod,read_add,read_sub,
    read_one,read_X,read_mul,read_z,← line,pow_zero,one_mul,pow_one]

theorem read_layer (k : ℕ) : read (layer (r (N:=N)) s k) = layerData N k := by
  simp only [layer,layerData,read_sum,read_prod,read_neg,read_mul,read_top,read_bottom]

theorem read_rows (w : State) : read (rows (r (N:=N)) s w) = rowData N w := by
  simp only [rows,byDegree,rowData,read_mul,read_prod,read_power,read_layer]

theorem read_columns (w : State) : read (columns (r (N:=N)) s w) = colData N w := by
  simp only [columns,column,colData,read_sum,read_prod,read_mul,read_power,read_top,read_bottom]

end Cut

def coeffL (p : State) (a x : Exp N) : ℕ → ℤ :=
  Cut.times (Cut.rowData N p) (Cut.insideData N) (a.sumElim x)

def coeffR (p : State) (b y : Exp N) : ℕ → ℤ :=
  Cut.times (Cut.colData N p) (Cut.insideData N) (b.sumElim y)

theorem entry_explicit (N : ℕ) :
    ∃ U V : State → Exp N → Exp N → ZP,
    (∀ p a x k, coeffL p a x k = (U p a x).coeff k) ∧
    (∀ p b y k, coeffR p b y k = (V p b y).coeff k) ∧ ∀ a x b y,
      (1-Polynomial.X)^(N^2) * entry a x b y =
      ∑ p ∈ states (((Fintype.card (Side N))^2 : ℕ) : ℤ),
        Polynomial.X ^ weight p * (U p a x * V p b y) := by
  let u (p : State) := rows (r (N:=N)) s p * inside N
  let v (p : State) := columns (r (N:=N)) s p * inside N
  refine ⟨fun p a x => (u p).coeff (a.sumElim x), fun p b y => (v p).coeff (b.sumElim y), ?_, ?_, ?_⟩
  · intro p a x k
    change _ = Cut.read (u p) (a.sumElim x) k
    unfold u
    rw [coeffL,Cut.read_mul,Cut.read_rows,Cut.read_inside]
  · intro p b y k
    change _ = Cut.read (v p) (b.sumElim y) k
    unfold v
    rw [coeffR,Cut.read_mul,Cut.read_columns,Cut.read_inside]
  intro a x b y
  unfold entry
  rw [← coeff_C_mul,map_pow,map_sub,map_one,by_partitions N,coeff_sum]
  exact sum_congr rfl fun p _ => by
    unfold z
    rw [← map_pow C, coeff_C_mul]
    change Polynomial.X ^ weight p * (rename Sum.inl (u p) * rename Sum.inr (v p)).coeff _ = _
    rw [key,read_mul]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing
end
