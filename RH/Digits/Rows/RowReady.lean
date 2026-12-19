module
public import RH.Digits.Rows.RowBook
public import RH.Bounds.PrimePowers.High.Install
public import RH.Bounds.PrimePowers.Low.Reach

/-! The closing observation refines the alphabet. Every older signal
then reads the original coordinates via its projection. -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.RowBook
open Primes DigitLabels Activation

variable {E F I : Type} {n : ℕ} (a : RowBook E I n)

/-- The accumulator has served its purpose. After closing, both arrays
record the only remaining signal, namely the fixed output. -/
def finalize (D : Data F) (back : F → E) : RowBook F I n where
  data := D.center
  order := a.order
  points := a.points
  speed := a.speed
  rule := a.rule
  signal i := a.signal i ∘ back
  output i := a.output i ∘ back
  acc i := a.output i ∘ back

variable {a} {Q : DigitPrime ℚ} {L : Band} {V : View Plane E} {U : View Plane F}
    {low : I → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

theorem Presents.finish (h : a.Presents L V low y w) {D : Data F} (hu : Shows D.cols U)
    (back : F → E) :
    (a.finalize D back).Presents L U.center (fun i => (low i).comap back)
      (fun i => y i ∘ back) (fun i => y i ∘ back) :=
  ⟨Shows.center (d := D) hu,h.hull,h.height,h.digits,fun i e => h.low i (back e),
    fun i e => h.high i (back e),fun i e => h.high i (back e)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.RowBook
end
