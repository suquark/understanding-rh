module
public import RH.Digits.Rows.RowBook

/-! Initialize the alphabet with two blocks of digits. Row i combines
the two residues as xᵢ + qᵐ yᵢ. The same integer initializes both the
fixed output and the running sum. -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.RowBook
open Primes DigitLabels

abbrev Letters (q m k n : ℕ) := Vec n (q^m) × Vec n (q^k)

def tag (q m k : ℕ) {n : ℕ} (r : ZMod (q^(m+k)) → ℤ) (i : Fin n)
    (x : Letters q m k n) : ℤ := r (↑((x.1 i).val + q^m * (x.2 i).val))

def first (q m k n : ℕ) [NeZero q] (r : ZMod (q^(m+k)) → ℤ)
    (D : Finset ExactSites.Coord) : RowBook (Letters q m k n) Empty n :=
  let a := (Labels.modular (q^m)).vec n
  let b := (Labels.modular (q^k)).vec n
  { data := Data.prod ⟨a,block a (ordered D) id⟩ ⟨b,block b (ordered D) id⟩
    order := DigitOrder.empty
    points := Empty.elim
    speed := Empty.elim
    rule := Empty.elim
    signal := Empty.elim
    output := tag q m k r
    acc := tag q m k r }

variable (Q : DigitPrime ℚ) (plan : Plan) (m n : ℕ)
  (D : Finset ExactSites.Coord) {anchor : Finset Plane}

theorem first_ok (L : Band) (hD : D.image ExactSites.point = anchor) :
    let y := fun (i : Fin n) (x : Letters Q.q m plan.extra n) =>
      Q.rep (m+plan.extra) (↑((x.1 i).val + Q.q^m*(x.2 i).val))
    (first Q.q m plan.extra n (fun z => (Q.rep (m+plan.extra) z).val.num) D).Presents (Q:=Q) L
      ((View.copies anchor id).prod (View.copies anchor id)) (fun i : Empty => i.elim) y y := by
  dsimp only
  let a := (Labels.modular (Q.q^m)).vec n
  let b := (Labels.modular (Q.q^plan.extra)).vec n
  have exacts : ∀ z, (∃ p ∈ ordered D, ExactSites.point p = z) ↔ z ∈ anchor := by
    rw [← hD]
    simp only [ordered_mem,Finset.mem_image,implies_true]
  refine ⟨?_,fun i => i.elim,fun i => i.elim,fun _ _ i => i.elim,fun i => i.elim,
    fun _ _ => rfl,fun _ _ => rfl⟩
  exact ((copies a id _ _ exacts).pull Prod.fst).join ((copies b id _ _ exacts).pull Prod.snd)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.RowBook
end
