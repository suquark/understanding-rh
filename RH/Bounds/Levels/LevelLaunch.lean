import RH.Bounds.Levels.LevelProgram
import RH.Primes.Intervals.RationalAux
import RH.Digits.Progress.UnboundedOn
import RH.Primes.Grid.ExactBands

/-! The secondary prime, the digit exponent and both low tables are
computed here. The only remaining row data are the signed letters,
the finite shift vector and the table of high intervals. -/
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitSum Primes High
open NumberField
namespace ExactPrice.Temperatures.Levels

def second (q m : ℕ) [h : Fact q.Prime] : Nat.Primes :=
  by
    obtain ⟨p,hp,-,-⟩ := auxiliaryPrime (q^(5*m)) (pow_pos h.out.pos _)
    exact ⟨p,hp⟩

theorem second_ok (Q : DigitPrime ℚ) {V : ℕ} (hV : Resonance.Initial.height Q ≤ V)
    (m : ℕ) (hm : 2*V ≤ m) :
    second Q.q m = (rational_auxiliary Q hV m hm).prime := by
  apply Subtype.ext
  unfold second rational_auxiliary
  generalize auxiliaryPrime (Q.q^(5*m)) (pow_pos Q.q_pos _) = y
  obtain ⟨p,a,b,c⟩ := y
  rfl

variable {E I : Type} {n N : ℕ} (a : RowBook E I n)
    (q t J A : ℕ) [Fact q.Prime] (z : Fin N → Fin (2*t)) (DH : IntervalTable)

abbrev shiftReady :=
  let m := (q^t)^J
  Restart.Wait q m (second q m).val (ExactBands.rows q m z).2

def launch (ok : shiftReady q t J z) : ℕ → CommonRow.Demand :=
  let b := q^t
  let m := b^J
  let p := second q m
  letI : Fact p.val.Prime := ⟨p.property⟩
  let d := ExactBands.rows q m z
  ordersAt a q b m p.val J (100*digitExponent+3) A d.1 d.2 DH ok

end ExactPrice.Temperatures.Levels
