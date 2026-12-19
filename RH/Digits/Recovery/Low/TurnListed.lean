module
public import RH.Digits.Recovery.Low.TurnReport

/-! One run returns both the list of labels and all final columns.
The equivalence in the proof only compares the concrete labels to the
abstract labels of the realization. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
open NumberField Resonance Primes Birth IntegerPad DigitLabels

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
    {Q : DigitPrime K} {p : Params Q.q} {n b : ℕ} {r : Realization Q p n}

theorem coded.run (verified : coded b r) (e : (b:ℝ) = p.B)
    (a : Resonance.Labels Q.q n → Start n Pairs)
    (h : ∀ i, a i = (Initial.ctrl i,fun j => chart K (Initial.input Q j i))) :
    (plan b p.count n p.k (Initial.rows Q.q n b) a).Matches r.f r.T.view (report r.fork) := by
  let d := Initial.rows Q.q n b
  have view : Displays d (Equiv.refl _) (Initial.start p n).view := by
    have u : ((b:ℚ):ℝ) = p.B := by rwa [Rat.cast_natCast]
    have old := Initial.rows_ok (n:=n) p u
    intro z x y
    rw [← old]
    simp [d,Column.pull]
  exact verified d (Equiv.refl _) a view h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
end
