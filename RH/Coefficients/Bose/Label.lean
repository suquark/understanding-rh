module
public import RH.Coefficients.Bose.Signal

/-! Select a label and map the coefficients to the priced field.
The row variables remain indeterminates. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Signal
variable {R L X Y K : Type} [CommRing R] [CommRing K] (j : R →+* K)

def atLabel (l : L) : Signal R L X →+* MvPolynomial X K :=
  (Pi.evalRingHom _ l).comp (Signal.map j)

lemma atLabel_apply (l : L) (x : Signal R L X) : atLabel j l x = Signal.map j x l := rfl

lemma atLabel_C (l : L) (z : L → R) :
    atLabel j l (X := X) (Signal.C z) = MvPolynomial.C (j (z l)) := by
  rw [atLabel_apply,Signal.map_apply,Signal.C_apply,MvPolynomial.map_C]

lemma atLabel_var (l : L) (i : X) :
    atLabel (L:=L) j l (Signal.var i) = MvPolynomial.X i := by
  rw [atLabel_apply,Signal.map_var,Signal.var_apply]

lemma atLabel_rename (l : L) (f : X → Y) (x : Signal R L X) :
    atLabel j l (Signal.rename f x) = MvPolynomial.rename f (atLabel j l x) := by
  rw [atLabel_apply,atLabel_apply,Signal.map_rename,Signal.rename_apply]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Signal
end
