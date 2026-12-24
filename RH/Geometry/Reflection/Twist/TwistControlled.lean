module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Pages

public import RH.Geometry.Reflection.Twist.TwistForm
import RH.Geometry.Reflection.Twist.TwistTagPrice

/-!
# Controlled vector tensors and independent blocks

We view a controlled vector as a special case of a tagged tensor.
We describe its powers (vector entries indexed by words, tag words
copied on the controls) and independently chosen blocks of words.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K I X N C : Type} [Field K] (Q : Plane) (S : Finset Plane)

/-- Controlled-vector tensor: payload vector at Q, tag on controls. -/
def cv [Finite I] [Finite X] (v : I → X → K) : Obj K Plane :=
  tagObj (ctr S) (Layout.atom Q X) v

/-- Successive lanes of controlled vectors for a list `w` of tag words. -/
def expand [Fintype N] (v : I → X → K) (w : C → N → I) : C → (N → X) → K :=
  fun c => tpi (fun n => v (w c n))

variable [Finite X] [Nonempty ↥S] (v : I → X → K)

lemma cv_pow [Finite I] (N : Type) [Fintype N] :
    cv Q S (expand v (id : (N → I) → (N → I))) = cv Q S v ^ Fintype.card N := by
  unfold cv
  rw [← tagObj_pow]
  exact tagObj_congr (Equiv.refl _) (fun _ _ _ h n hs => congrFun (h hs) n) (fun _ _ => rfl)

/-- Use the word list in a number of blocks, choosing independently in each. -/
def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2

lemma cv_blocks [Finite C] [Fintype N] (A : Type) [Fintype A] (w : C → N → I) :
    cv Q S (expand v (blocksList A w)) = cv Q S (expand v w) ^ Fintype.card A := by
  rw [← cv_pow]
  unfold cv
  refine tagObj_congr (Equiv.curry _ _ _) (fun _ _ _ h hs => congrArg _ (h hs)) ?_
  intro c x
  simp only [expand, tpi_apply, Fintype.prod_prod_type]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
