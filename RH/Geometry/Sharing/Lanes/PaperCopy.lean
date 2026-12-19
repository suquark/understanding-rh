module
public import RH.Bounds.Demand.DemandRate

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice 
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting 
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width
open Flat.Cap SquareCopy

/-- Extending a common label is the same diagonal on the disjoint union
of the lists of observations. The lists may name coincident sites. -/
lemma attach_shared (K : Type) [Field K] {P Q : Type} [Fintype P] [Fintype Q]
    (a : P → Plane) (b : Q → Plane) (o : P) (A : Type) [Finite A] [DecidableEq A] :
    (Direct.attached (Layout.shared a A) (shared P A K) (fun z => z o) b).obj =
      (Raw.label K (Sum.elim a b) A).obj := by
  symm
  rw [Raw.obj_eq]
  refine .inl ⟨Equiv.sumArrowEquivProdArrow ..,
    fun _ _ _ h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,?_⟩
  intro z
  change shared (P ⊕ Q) A K z =
    if ∀ i, z (.inr i) = z (.inl o) then shared P A K (fun i => z (.inl i)) else 0
  have shared_iff : (∀ i j, z i = z j) ↔ (∀ i, z (.inr i) = z (.inl o)) ∧
      (∀ i j, z (.inl i) = z (.inl j)) := by
    constructor
    · exact fun h => ⟨fun _ => h _ _,fun _ _ => h _ _⟩
    · rintro ⟨h,g⟩
      have e (i) : z i = z (.inl o) := by
        cases i with
        | inl j => exact g j o
        | inr j => exact h j
      exact fun i j => (e i).trans (e j).symm
  simp only [shared,shared_iff,← ite_and]
  split_ifs <;> rfl

end Width

end Certified.Watch
end
