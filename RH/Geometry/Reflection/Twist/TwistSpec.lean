module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Pages
public import RH.Tensor.Wires.Basic

/-!
# The twist price laws

Interface between the algebraic analysis of the twist (§ "The price of a
permutation") and the geometric unfolding argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate Filter Topology

variable {A : Type}

/-- Diagonal sites: old label at `a` (on page 1), also at `b` (on page 2). -/
def double (a : A → Plane) (b : Plane) (S : Finset Plane) : Option A → Pages S :=
  (Option.elim · (page2 S b) (page1 S ∘ a))

/-- Mirror tensor: copies of the original word at `a`, of its permutation at `b`,
and of the permutation itself at `S`. -/
abbrev mirrorRaw (K : Type) [Field K] [Finite A]
    (a : A → Plane) (b : Plane) (S : Finset Plane) (D : Type) [Finite D] (n : ℕ) :
    Raw K Plane :=
  stamp (Layout.shared (Option.elim · b a) (Fin n → D))
    (fun (π : Equiv.Perm (Fin n)) x =>
      if ∀ i, x none ∘ π = x (some i) then (1 : K) else 0)
    (Subtype.val : S → Plane)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
