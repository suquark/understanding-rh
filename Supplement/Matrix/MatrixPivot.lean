module
public import Supplement.Matrix.MatrixSteps

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
open Matrix
variable {n : ℕ}

/-- There are no off-diagonal entries in either the row or the column. -/
def Clear (A : Sq n) (i : Fin n) : Prop :=
  ∀ j, j ≠ i → A j i = 0 ∧ A i j = 0

lemma Clear.flip {A : Sq n} {i : Fin n} (h : Clear A i) : Clear Aᵀ i :=
  fun j hj => (h j hj).symm

lemma retain_col {A : Sq n} {i k : Fin n} (h : Clear A i) (hi : i ≠ k) :
    Clear (reduceCol A k).now i := by
  intro j hj
  simp [reduceCol_apply,(h _ hj).1,(h _ hj).2,(h _ hi.symm).1,(h _ hi.symm).2]

lemma retain_swap {A : Sq n} {i k r : Fin n} (h : Clear A i) (hi : i ≠ k)
    (hp : A r k ≠ 0) : Clear (exchange A k r).now i := by
  have ir : i ≠ r := by
    rintro rfl
    exact hp (h k hi.symm).2
  have eq := Equiv.swap_apply_of_ne_of_ne hi ir
  intro j hj
  have ne : Equiv.swap k r j ≠ i :=
    fun e => hj ((Equiv.swap k r).injective (e.trans eq.symm))
  change (perm k r * A) j i = 0 ∧ (perm k r * A) i j = 0
  rw [perm_mul,perm_mul,eq]
  exact ⟨(h _ ne).1,(h _ hj).2⟩

def reduceBoth (A : Sq n) (k : Fin n) : Change A :=
  let a := reduceCol A k
  a.next (reduceCol a.nowᵀ k).transpose

lemma retain_both {A : Sq n} {i k : Fin n} (h : Clear A i) (hi : i ≠ k) :
    Clear (reduceBoth A k).now i :=
  (retain_col (retain_col h hi).flip hi).flip

lemma col_rem (A : Sq n) {i k : Fin n} (hi : i ≠ k) :
    (reduceBoth A k).now i k = A i k % A k k := by
  change (reduceCol (reduceCol A k).nowᵀ k).now k i = _
  rw [reduceCol_row,transpose_apply,reduceCol_rem _ hi]

lemma row_rem (A : Sq n) {i k : Fin n} (hi : i ≠ k) :
    (reduceBoth A k).now k i = A k i % A k k := by
  change (reduceCol (reduceCol A k).nowᵀ k).now i k = _
  rw [reduceCol_rem _ hi,transpose_apply,transpose_apply,reduceCol_row,reduceCol_row]

/-- A zero pivot is larger in this order than every nonzero pivot. -/
def weight (p : ℤ) : ℕ × ℕ := (if p = 0 then 1 else 0,p.natAbs)

lemma smaller {p q r : ℤ} (hr : r ≠ 0) (he : r = q % p) :
    Prod.Lex (· < ·) (· < ·) (weight r) (weight p) := by
  by_cases hp : p = 0
  · simp only [weight,ite_eq_left hp,ite_eq_right hr]
    exact .left _ _ (by decide)
  simp only [weight,ite_eq_right hp,ite_eq_right hr]
  rw [he]
  have lo := Int.emod_nonneg q hp
  have lt := Int.emod_lt q hp
  exact Prod.Lex.right 0 (show (q%p).natAbs < p.natAbs by omega)

/-- Exchange a nonzero remainder into the pivot. The first index is
chosen in the ordinary order on Fin n, with the column preferred at a tie. -/
def rest (A : Sq n) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ≠ k ∧ (A i k ≠ 0 ∨ A k i ≠ 0)

lemma done {A : Sq n} {k : Fin n} (he : ¬(rest A k).Nonempty) : Clear A k := by
  intro i hi
  by_contra h
  exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi,by tauto⟩⟩

structure Smaller (A : Sq n) (k : Fin n) where
  move : Change A
  lt : Prod.Lex (· < ·) (· < ·) (weight (move.now k k)) (weight (A k k))
  keeps : ∀ i, i ≠ k → Clear A i → Clear move.now i

def step (A : Sq n) (k : Fin n) (h : (rest (reduceBoth A k).now k).Nonempty) :
    Smaller A k := by
  let a := reduceBoth A k
  let B := a.now
  let s := rest B k
  let r := s.min' h
  have hr : r ≠ k ∧ (B r k ≠ 0 ∨ B k r ≠ 0) := (Finset.mem_filter.mp (s.min'_mem h)).2
  by_cases hp : B r k ≠ 0
  · refine ⟨a.next (exchange B k r),?_,fun _ hk prev => retain_swap (retain_both prev hk) hk hp⟩
    change Prod.Lex _ _ (weight ((perm k r * B) k k)) _
    rw [perm_mul,Equiv.swap_apply_left]
    exact smaller hp (col_rem A hr.1)
  · have q := hr.2.resolve_left hp
    have ht : Bᵀ r k ≠ 0 := q
    refine ⟨a.next (exchange Bᵀ k r).transpose,?_,fun _ hk prev =>
      (retain_swap (retain_both prev hk).flip hk ht).flip⟩
    change Prod.Lex _ _ (weight ((perm k r * Bᵀ) k k)) _
    rw [perm_mul,Equiv.swap_apply_left]
    exact smaller q (row_rem A hr.1)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
end
