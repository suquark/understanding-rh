import RH.Digits.Addition.RawFinish
import RH.Digits.Slot.SignalEntry
import RH.Digits.Slot.SignalLow

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation.LowSensors Observation DigitSum
open PriceDescent.Window Thermal.Witness Resonance
open ResidueGrowth

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Packed

omit [NumberField K] in
theorem staged (Z : Kit K) (J : Ice G (ZMod Q.q)) (n : ℕ) (hn : 0 < n)
    (digits : NaturalDigits Q) (fit : Fits Q D plan s)
    (ht : plan.pad < s.m) (f : Fin (s.N - s.m) → Addend n)
    (step : ∀ j, (f j).Covers Z Q D (Ordinary.position s ht j) J) :
    ((beginAt Q.q s.m plan.extra n s.N).partialBook f (s.N-s.m)).Growing
      Z Q plan D s s.N J := by
  have hr : (ReadFrame.atDepth s.N).Good := (ReadFrame.calibrated
    (by exact_mod_cast s.m_pos.trans_le s.m_le_N : 0 < (s.N:ℝ))).1
  let v := beginAt Q.q s.m plan.extra n s.N
  suffices ∀ i ≤ s.N - s.m, (v.partialBook f i).Growing Z Q plan D s (s.m+i) J by
    simpa only [Nat.add_sub_of_le s.m_le_N] using this _ le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [partial_zero,Nat.add_zero]
    unfold v
    rw [begin_ok digits]
    exact first_exact fit hr n
  | succ i ih =>
    rw [partial_step v f _ hi]
    exact Packed.next (d := Ordinary.position s ht ⟨i,hi⟩) (v.partialBook f i) (f ⟨i,hi⟩)
      (ih (Nat.le_of_lt hi)) hn fit rfl (step ⟨i,hi⟩)

variable [PrimeBase K]

theorem generated (Z : Kit K) (i : ℚ →+* K) (P : Paired Z (ints i) Q.res G)
    (t A : ℕ) (digits : NaturalDigits Q) (large : 10^6 ≤ Q.q) (hA : Q.C ≤ A)
    (s : Scale Q.q sa) {n : ℕ} [NeZero n]
    (width : (extraFor (Module.finrank ℚ ℚ) t 1 A:ℝ) * Q.c + Q.C ≤ s.m * Q.c)
    (fit : Fits Q D ⟨t,extraFor (Module.finrank ℚ ℚ) t 1 A⟩ s)
    (ht : t < s.m) (f : Fin (s.N - s.m) → Addend n)
    (step : ∀ j, (f j).Covers Z Q D (Ordinary.position s ht j) P.sheet) :
    (run Q.q s.m (extraFor (Module.finrank ℚ ℚ) t 1 A) n s.N f).Collected Z i Q P s (100*D+3) (extraFor (Module.finrank ℚ ℚ) t 1 A) :=
  close_exact Z i P t A large hA s width (digits.rep s.N) _
    (staged Z P.sheet n (NeZero.pos n) digits fit ht f step)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Packed
end
