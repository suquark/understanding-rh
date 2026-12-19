import RH.Digits.Recovery.Low.TurnRows
import RH.Digits.Recovery.Low.TurnNatural

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.NumericPulse
open Fan.PulseCode Resonance DigitLabels Primes NumberField

variable [IntegralChart ℚ] {n b : ℕ} {Q : DigitPrime ℚ} {p : Params Q.q} {sa : ScaleParams}
  {s : Scale Q.q sa} {d : Digit s} {r : Realization Q p n}

omit [IntegralChart ℚ] in
theorem step (h : NaturalDigits Q) (j : ℕ) :
    Rat.integerIndex (Q.step j) = (Q.q:ℤ)^j := by
  change (Q.step j).val.num = _
  rw [DigitPrime.step,h.rep,ZMod.val_natCast_of_lt
    (Nat.pow_lt_pow_right Q.prime_q.one_lt (Nat.lt_succ_self j)),Nat.cast_pow]

theorem explicit_seed (h : NaturalDigits Q) :
    seed Q n = (fun e => (Initial.index e,fun i => Initial.pairZ i e)) := by
  funext e
  refine Prod.ext rfl ?_
  funext i
  change chart ℚ (Initial.input Q i e) = Initial.pairZ i e
  rw [Initial.pairZ_ok h]
  exact Prod.ext (read_integer _) (read_integer _)

theorem low_exact (h : NaturalDigits Q) (t : Tuned Q p d) (eb : (b:ℚ) = d.sizeQ)
    (program : coded b r) :
    ∃ u : r.T.E ≃ (Fan.PulseCode.output Q.q b p.count n p.k).E,
      ((low Q.q b p.count n p.k d.j).pull u).Matches s.L r.T.view (r.lows s) (r.z d) := by
  have cert := issued t eb program
  rw [explicit_seed h,read_integer,step h] at cert
  obtain ⟨u,row⟩ := cert
  have good : Printed d r ((low Q.q b p.count n p.k d.j).pull u) := row
  have add := fun i e' => (good.add i e').trans (read_integer _)
  refine ⟨u,good.view,good.hull,good.height,good.digits,?_,add,add⟩
  exact fun i e' => (good.signal i e').trans (read_integer _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.NumericPulse
