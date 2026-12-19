module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Twist.TwistForm
public import RH.Geometry.Reflection.Twist.TwistTagPrice

/-!
# Finite costs and block repetition

Normalized experiments on exact multiples of one block.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K : Type} [Field K] {S : Finset Plane}

variable [Nonempty ↥S]

variable {A : Type} [Finite A]

/-- For a label on two pages the twist is the mirror tensor. -/
lemma twist_mirror (a : A → Plane) (b : Plane) (hb : b ∉ S) (D : Type) [Finite D] (n : ℕ) :
    twist (full (Fin n)) (Raw.label K (double a b S) D) = (mirrorRaw K a b S D n).obj := by
  rw [twist, mirrorRaw, ← tagObj_eq_stamp]
  apply tagObj_congr (Equiv.piComm (fun (_ : Fin n) (_ : Option A) => D))
  · intro s x y h i hi
    have e : s = foldPages (double a b S i) := by
      rw [hi]; cases i <;> simp [double]
    exact funext fun k => h _ e.symm k i rfl
  · intro σ x
    let y := pullLanes (Layout.shared (double a b S) D) (action S σ) x
    change (∏ k, shared (Option A) D K (y k)) = _
    have cond (z : Option A → D) : (∀ i j, z i = z j) ↔ ∀ i, z none = z (some i) := by
      refine ⟨fun h i => h .., fun h i j => ?_⟩
      have h' (i) : z none = z i := by cases i; rfl; exact h _
      exact (h' i).symm.trans (h' j)
    simp only [shared, cond, y, pull_shared, double, Option.elim_none, Option.elim_some,
      Function.comp_apply, action_page1, Perm.one_apply, action_page2, ite_eq_right hb,
      Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
    exact if_congr forall_comm rfl rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
