module
public import Supplement.Matrix.MatrixPivot

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
open Matrix
variable {n : ℕ}

structure Line (A : Sq n) (k : Fin n) where
  move : Change A
  clears : Clear move.now k
  keeps : ∀ i, i ≠ k → Clear A i → Clear move.now i

/-- If there is a nonzero remainder, its absolute value is smaller.
A zero pivot needs just one exchange. -/
def isolate (A : Sq n) (k : Fin n) : Line A k :=
  if h : (rest (reduceBoth A k).now k).Nonempty then
    let a := step A k h
    let b := isolate a.move.now k
    ⟨a.move.next b.move,b.clears,fun i ne ok => b.keeps i ne (a.keeps i ne ok)⟩
  else ⟨reduceBoth A k,done h,fun _ ne ok => retain_both ok ne⟩
termination_by weight (A k k)
decreasing_by exact (step A k h).lt

theorem keep {A : Sq n} {i : Fin n} {is : List (Fin n)} (a : Line A i)
    (b : {c : Change a.move.now // ∀ j, j ∈ is ∨ Clear a.move.now j → Clear c.now j}) :
    ∀ j, j ∈ i::is ∨ Clear A j → Clear (a.move.next b.val).now j := by
  intro j h
  apply b.property j
  rcases eq_or_ne j i with eq|ne
  · subst j
    exact .inr a.clears
  · rw [List.mem_cons] at h
    rcases h with hij|ok
    · exact .inl (hij.resolve_left ne)
    · exact .inr (a.keeps j ne ok)

/-- The recursion also preserves all previously isolated diagonal positions. -/
def process (A : Sq n) (keys : List (Fin n)) :
    {a : Change A // ∀ j, j ∈ keys ∨ Clear A j → Clear a.now j} :=
  match keys with
  | [] => ⟨Change.id A,fun _ h => h.resolve_left (by simp)⟩
  | i::is =>
    let a := isolate A i
    let b := process a.move.now is
    ⟨a.move.next b.val,keep a b⟩
termination_by structural keys

def signs (A : Sq n) (i : Fin n) : ℤ := if A i i < 0 then -1 else 1

def positive (A : Sq n) : Change A where
  now := Matrix.diagonal (signs A) * A
  left := Matrix.diagonal (signs A)
  right := 1
  undoL := Matrix.diagonal (signs A)
  undoR := 1
  forward := by simp
  backward := by
    rw [Matrix.mul_one]
    ext i j
    simp only [Matrix.diagonal_mul, signs]
    split <;> simp

def compute (A : Sq n) : Change A :=
  let d := (process A (List.finRange n)).val
  d.next (positive d.now)

def entries (A : Sq n) (j : Fin n) := ((compute A).now j j).natAbs

theorem diagonal_eq (A : Sq n) :
    (compute A).now = Matrix.diagonal (fun i => (entries A i : ℤ)) := by
  let d := (process A (List.finRange n)).val
  have iso (i : Fin n) : Clear d.now i :=
    (process A (List.finRange n)).property i (.inl (by simp))
  have value (i j : Fin n) :
      (compute A).now i j = signs d.now i * d.now i j := Matrix.diagonal_mul _ _ _ _
  ext i j
  rw [Matrix.diagonal_apply]
  split
  · subst j
    rw [entries,value,Int.natCast_natAbs,abs_of_nonneg]
    unfold signs
    split <;> simp <;> omega
  · rename_i h
    rw [value,(iso j i h).1,mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
end
