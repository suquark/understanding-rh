module
public import RH.Coefficients.Score.ShiftBox
public import RH.Coefficients.Score.PowerShift
public import Mathlib.Algebra.MvPolynomial.Rename

/-! Keep the original taps. Each additional tap z_i - Z_i uses exactly
one private row Z_i. A corrected entry changes only the coefficient,
never the sites or the signs of the degree scores. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor
open Graded
variable {R K L X Y : Type} [CommRing R] [Field K] [Fintype Y]

def system (T : Bose R L X) (a r : Y → Pair) (z : Y → Signal R L X) :
    Bose R L (X ⊕ Y) :=
  (T.addRows r).addTaps a (fun i => Signal.rename Sum.inl (z i) - Signal.var (.inr i))

def entry (T : Bose R L X) (z : Y → Signal R L X) (p : ℕ) (b : Y → Signal R L X × Signal R L X)
    (l : L) (d : Deg (X ⊕ Y) (T.I ⊕ Y)) : R :=
  MvPolynomial.lcoeff R (Graded.split d).1.1
    (T.powers (Graded.split d).1.2 l *
      ∏ i : Y, PowerProjection.J p (d.2 (.inr i)) (d.1 (.inr i)) (z i l) ((b i).1 l,(b i).2 l))

def grid (φ : R →+* K) (t : ℝ) (T : Bose R L X) (a r : Y → Pair)
    (z : Y → Signal R L X) (p : ℕ) (b : Y → Signal R L X × Signal R L X) :
    Graded K L (X ⊕ Y) (T.I ⊕ Y) where
  label := T.label
  row x := ((system T a r z).row x).site
  tap i := ((system T a r z).loc i).site
  score := (system T a r z).score t
  coeff l d := φ (entry T z p b l d)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
