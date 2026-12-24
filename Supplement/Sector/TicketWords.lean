import Supplement.Sector.TicketInput

/- A word distributes a fixed total over the copies at each degree leg.
   Enumerate each leg within its own bound. Only the correctness proof
   refers to the external names J or to finitely supported functions. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace TicketInput

variable {I J : Type}

/-- Entries along one leg, in copy order. A zero total has one allocation. -/
abbrev Splits (N u : ℕ) :=
  {f : Fin N → Fin (u+1) // ∑ k, (f k).val = u}

/-- The printer lists powers first and row degrees second. -/
abbrev Assignments (N : ℕ) (a d : I → ℕ) :=
  ((i : I) → Splits N (a i)) × ((i : I) → Splits N (d i))

variable {N : ℕ} {a d : I → ℕ}

def power (v : Assignments N a d) (k : Fin N) (i : I) : ℕ := ((v.1 i).val k).val

def degree (v : Assignments N a d) (k : Fin N) (i : I) : ℕ := ((v.2 i).val k).val

theorem assign_ext {x y : Assignments N a d}
    (h : ∀ k i, power x k i = power y k i)
    (g : ∀ k i, degree x k i = degree y k i) : x = y :=
  Prod.ext (funext fun i => Subtype.ext (funext fun k => Fin.ext (h k i)))
    (funext fun i => Subtype.ext (funext fun k => Fin.ext (g k i)))

/-- Check that enumeration and equality are available with no choice of an
    enumeration or an equality test on the external set of names. -/
def assignments [Fintype I] [DecidableEq I] (N : ℕ) (a d : I → ℕ) :
    Finset (Assignments N a d) := Finset.univ

def sameAssignment [Fintype I] [DecidableEq I] (x y : Assignments N a d) : Bool :=
  decide (x = y)

private def splitEquiv (N u : ℕ) : Splits N u ≃ Graded.Word N u where
  toFun f := ⟨fun k => (f.val k).val, f.property⟩
  invFun w := ⟨fun k => ⟨w k, Nat.lt_succ_of_le (w.le k)⟩, w.sum_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite J]

private noncomputable def byAxis (e : I ≃ J) (N : ℕ) (u : J →₀ ℕ) :
    ((i : I) → Splits N (u (e i))) ≃ Graded.Word N u :=
  (Equiv.piCongrRight fun i => splitEquiv N (u (e i))).trans
    ((Equiv.piCongrLeft (fun j => Graded.Word N (u j)) e).trans
      (Graded.Word.axesEquiv N u).symm)

private theorem byAxis_eq (e : I ≃ J) (N : ℕ) (u : J →₀ ℕ)
    (v : (i : I) → Splits N (u (e i))) (k : Fin N) (i : I) :
    ((v i).val k).val = ((byAxis e N u v) k) (e i) := by
  simp [byAxis, Graded.Word.axesEquiv, splitEquiv]

variable {X : Type} [Finite X]

/-- The graded array lists rows first. Exchange the two blocks and
    transport each coordinate to its original leg. -/
noncomputable def assignEquiv (er : I ≃ X) (et : I ≃ J) (N : ℕ) (D : Graded.Deg X J) :
    Assignments N (D.2 ∘ et) (D.1 ∘ er) ≃ Graded.Word N D :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (byAxis er N D.1) (byAxis et N D.2)).trans
      (Graded.Word.prodEquiv N D).symm)

theorem power_eq (er : I ≃ X) (et : I ≃ J) (N : ℕ) (D : Graded.Deg X J)
    (v : Assignments N (D.2 ∘ et) (D.1 ∘ er)) (k : Fin N) (i : I) :
    power v k i = ((assignEquiv er et N D v) k).2 (et i) :=
  byAxis_eq et N D.2 v.1 k i

theorem degree_eq (er : I ≃ X) (et : I ≃ J) (N : ℕ) (D : Graded.Deg X J)
    (v : Assignments N (D.2 ∘ et) (D.1 ∘ er)) (k : Fin N) (i : I) :
    degree v k i = ((assignEquiv er et N D v) k).1 (er i) :=
  byAxis_eq er N D.1 v.2 k i

end TicketInput
