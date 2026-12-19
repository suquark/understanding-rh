import RH.Digits.Slot.SignalOutput
import RH.Digits.Recovery.Low.TurnLowCheck

namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Resonance NumberField DigitSum

def lowJob {q : ℕ} [NeZero q] (n : ℕ) (c : Slot q) :=
  NumericPulse.low q c.B c.bins n c.k c.j

def lowAdd {q : ℕ} [NeZero q] (n : ℕ) (c : Slot q) : Addend n :=
  ⟨_,_,lowJob n c⟩

def dispatch {q : ℕ} [NeZero q] (n : ℕ) (high : Slot q → Addend n) (c : Slot q) :=
  if c.early then lowAdd n c else high c

variable [IntegralChart ℚ] {Q : DigitPrime ℚ} {p : Params Q.q} {n : ℕ}
    {r : Realization Q p n} {sa : ScaleParams} {s : Scale Q.q sa}
    {hs : shift < s.m} {i : Fin (s.N-s.m)}

theorem low_ok (hn : NaturalDigits Q) (tuned : Tuned Q p (position s hs i))
    (program : Fan.PulseCode.coded (pulse Q.q s.m s.N i).B r) :
    let c := pulse Q.q s.m s.N i
    ∃ u : r.T.E ≃ (columns c n).E,
      ((lowJob n c).pull u).Matches s.L r.T.view (r.lows s) (r.z (position s hs i)) := by
  intro c
  obtain ⟨hj,_,hb,_,hk,hm,_⟩ := slot_correct tuned
  have read (m k j : ℕ) (em : m=p.count) (ek : k=p.k) (ej : j=(position s hs i).j) :
      ∃ u : r.T.E ≃ (Fan.PulseCode.output Q.q c.B m n k).E,
        ((NumericPulse.low Q.q c.B m n k j).pull u).Matches s.L r.T.view (r.lows s)
          (r.z (position s hs i)) := by
    subst m k j
    exact NumericPulse.low_exact hn tuned hb program
  exact read _ _ _ hm hk hj

end ResidueGrowth.Ordinary
