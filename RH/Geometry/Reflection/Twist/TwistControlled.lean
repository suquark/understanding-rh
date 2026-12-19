module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Geometry.CapacitySpec

public import RH.Geometry.Reflection.Twist.TwistForm
public import RH.Tensor.Cost.Sums
import RH.Geometry.Reflection.Twist.TwistTagPrice

/-!
# Controlled vector tensors and word types

We view a controlled vector as a special case of a tagged tensor.
We describe its powers (vector entries indexed by words, tag words
copied on the controls) and the subtensor of a prescribed word type.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K I X N C : Type} [Field K] (S : Finset Plane)

/-- Controlled-vector tensor: payload vector at the tip, tag on controls. -/
def cv [Finite I] [Finite X] (v : I → X → K) : Obj K Plane :=
  tagObj (ctr S) (Layout.atom tip X) v

lemma cv_eq_controlled (S : Finset Plane) {I X : Type} [Fintype I] [Finite X]
    (v : I → X → K) : cv S v = Capacity.controlled S v := by
  rw [cv, tagObj, Capacity.controlled, Raw.obj_eq]
  refine Or.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2, h.1⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag S v (x, r) = ∑ i, if r = fun _ => i then v i x else 0
  simp [tag, finsum_eq_sum_of_fintype]

/-- Successive lanes of controlled vectors for a list `w` of tag words. -/
def expand [Fintype N] (v : I → X → K) (w : C → N → I) : C → (N → X) → K :=
  fun c => tpi (fun n => v (w c n))

variable [Finite X] [Nonempty ↥S] (v : I → X → K)

lemma cv_pow [Finite I] (N : Type) [Fintype N] :
    cv S (expand v (id : (N → I) → (N → I))) = cv S v ^ Fintype.card N := by
  unfold cv
  rw [← tagObj_pow]
  exact tagObj_congr (Equiv.refl _) (fun _ _ _ h n hs => congrFun (h hs) n) (fun _ _ => rfl)

/-- Use the word list in a number of blocks, choosing independently in each. -/
def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2

lemma cv_blocks [Finite C] [Fintype N] (A : Type) [Fintype A] (w : C → N → I) :
    cv S (expand v (blocksList A w)) = cv S (expand v w) ^ Fintype.card A := by
  rw [← cv_pow]
  unfold cv
  refine tagObj_congr (Equiv.curry _ _ _) (fun _ _ _ h hs => congrArg _ (h hs)) ?_
  intro c x
  simp only [expand, tpi_apply, Fintype.prod_prod_type]
  rfl

variable [Finite I]

/-- Type fiber. -/
abbrev WordsOf {n : ℕ} (t : I → Fin (n+1)) :=
  {x : Fin n → I // wordType x = t}

/-- The controlled-vector power restricted to one type. -/
def cvType {n : ℕ} (t : I → Fin (n+1)) :=
  cv S (expand v (Subtype.val : WordsOf t → Fin n → I))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
