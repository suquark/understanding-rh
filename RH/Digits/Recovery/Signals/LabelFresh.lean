module
public import RH.Digits.Recovery.Signals.LabelOps
public import RH.Digits.Rows.DigitOrder
public import Mathlib.Data.Fintype.Perm

/-! The extra symbols have finite alphabets. Enumerate each alphabet
before reading its values at the specified rational positions. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open ExactSites (Coord point)
variable {X Y A I : Type}

namespace Labels

def arrows (a : Labels A) (o : DigitOrder I) : Labels (I → A) :=
  (a.vec o.n).change (o.enum.arrowCongr (Equiv.refl A))

/-- Put the first value back into a permutation. Every later value skips
that first value, preserving the order of the remaining digits. -/
def insertFirst {n : ℕ} : Fin (n+1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) :=
  let ins (p : Fin (n+1) × Equiv.Perm (Fin n)) :=
    (finSuccEquiv n).trans (p.2.optionCongr.trans (finSuccEquiv' p.1).symm)
  let del (f : Equiv.Perm (Fin (n+1))) :=
    (f 0, ((finSuccEquiv n).symm.trans (f.trans (finSuccEquiv' (f 0)))).removeNone)
  have h : Function.LeftInverse del ins := by
    rintro ⟨i,g⟩
    apply Prod.ext
    · rfl
    refine Eq.trans ?_ (Equiv.removeNone_optionCongr g)
    apply congrArg Equiv.removeNone
    ext x
    simp [ins]
  ⟨ins,del,h,h.rightInverse_of_card_le (by simp [Fintype.card_perm, Nat.factorial_succ])⟩

/-- Each block fixes the first value. Within a block the remaining
permutations use the same lexicographic order in one fewer digit. -/
def permutationOrder : (n : ℕ) → DigitOrder (Equiv.Perm (Fin n))
  | 0 => ⟨1,⟨fun _ => Equiv.refl _, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩⟩
  | n+1 =>
    let d := (DigitOrder.fin (n+1)).pair (permutationOrder n)
    ⟨d.n,d.enum.trans insertFirst⟩

def permutations (n : ℕ) : Labels (Equiv.Perm (Fin n)) :=
  let d := permutationOrder n
  { (fin d.n).change d.enum with eq := inferInstance }

end Labels

def outputs (o : DigitOrder I) (a : Labels A) (g : I → Finset Coord) : Data (I → A) :=
  let b := a.arrows o
  letI := a.eq
  ⟨b,(List.finRange o.n).flatMap fun j =>
    block b (ordered (g (o.enum j))) (fun x => x (o.enum j))⟩

theorem output_law [Finite I] (o : DigitOrder I) (a : Labels A)
    (sites : I → Finset Plane) (g : I → Finset Coord)
    (h : ∀ i z,(∃ p ∈ g i, point p = z) ↔ z ∈ sites i) :
    Shows (outputs o a g).cols (View.pi fun i => View.copies (sites i) id) := by
  let := a.eq
  intro z x y
  change (∀ c ∈ (List.finRange o.n).flatMap (fun j =>
    block (a.arrows o) (ordered (g (o.enum j))) (fun x => x (o.enum j))),
    point c.grid = z → c.letter x = c.letter y) ↔ ∀ i, z ∈ sites i → x i = y i
  have hk (j : Fin o.n) := copies (a.arrows o) (fun x => x (o.enum j))
    (ordered (g (o.enum j))) (sites (o.enum j)) (by intro z;simpa only [ordered_mem] using h (o.enum j) z)
  constructor
  · intro t i
    obtain ⟨j,rfl⟩ := o.enum.surjective i
    exact (hk j z x y).mp (fun c hc => t _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,hc⟩))
  · intro t c hc
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hc
    exact (hk j z x y).mpr (t (o.enum j)) c mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
