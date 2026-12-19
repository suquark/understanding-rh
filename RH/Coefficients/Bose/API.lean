module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Coefficients.Bose.Basic
public import RH.Coefficients.Bose.Coeff

/-!
# Using the Bose laws

Some specializations, including additivity on adding a linear model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L L' X Y I J : Type} [CommRing R] [Field K]
  {t : ℝ}

section model

variable [Fintype Y] [Finite I] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma model_addTaps [Finite J] (b : J → Pair) (B : J → Y → R) :
    (model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var) =
      model r (Sum.elim a b) (Sum.elim A B) := by
  refine ext rfl rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  rintro (i | j) <;> rfl

lemma prod_model :
    (T.prod (model r a A)).comap (Equiv.prodPUnit L).symm =
      (T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y))) := by
  refine ext ?_ rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  · exact View.ext fun _ _ _ => and_iff_left trivial
  · rintro (i | j)
    · rfl
    · change Signal.comap (fun _ => ()) (Signal.rename Sum.inr (Signal.lin (A j) Signal.var)) =
        Signal.lin (A j) (fun y => Signal.var (.inr y))
      simp [Signal.lin]

end model

lemma comap_weight_one [Finite X] [Finite Y] (w : BoseWeight K L X) :
    BoseWeight.comap (Equiv.prodPUnit L).symm (BoseWeight.prod w (Y := Y) (L' := Unit) 1) =
      BoseWeight.rename Sum.inl w := by
  rw [BoseWeight.prod, map_one, map_one, mul_one]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
