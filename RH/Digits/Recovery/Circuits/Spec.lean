module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Recovery.Circuits.Defs
public import RH.Digits.Recovery.Circuits.Circuit

/-!
# Pulse construction, statement

For any initial labels and view with the specified access to
controller and inputs, we can realize the abstract pulse circuit
on an extension with bounded birth error. The **final fork** is
particularly important: we bound the sizes of the packets being
multiplied there, as well as of the output.

Here lead and full values are run together, in the product ring.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField

/-- A vector of paired signals has both components within log width `h`. -/
def Narrow {n : ℕ} {E R : Type} [Semiring R] (x : Sig n E (R × R)) (h : ℝ) : Prop :=
  ∀ i e, WidthLE (x i e).1 h ∧ WidthLE (x i e).2 h

/-- Width control on all pairs of factors in a branch. -/
def BranchNarrow {q n : ℕ} {p : Params q} {E R : Type} [Semiring R]
    (b : Branch p n E (R × R)) (h : ℝ) : Prop :=
  (∀ i, Narrow (b.x i) h) ∧ (∀ j, Narrow (b.y j) h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
