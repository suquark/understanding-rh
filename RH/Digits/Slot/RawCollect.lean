import RH.Digits.Slot.RawInputs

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

namespace ResidueGrowth.Ordinary

def Verified (Z : Kit K) (Q : DigitPrime ℚ) (s : Scale Q.q sa)
    (J : Ice G (ZMod Q.q)) (A n : ℕ) (act : Slot q → Addend n) : Prop :=
  ∀ (h : shift < s.m) (i : Fin (s.N-s.m)) (j : Fin (count sa.J A)), i.val = j.val →
    (act (atIndex sa.J A j)).Covers Z Q digitExponent (position s h i) J

theorem run_eq (J A n : ℕ) (act : Slot q → Addend n) (q' m N a : ℕ) [NeZero q']
    (hq : q' = q) (hm : m = length J A) (hn : N = depth J A) (ha : a = pad)
    (f : Fin (N-m) → Addend n)
    (matchAct : ∀ i (j : Fin (count J A)), i.val = j.val → f i = act (atIndex J A j)) :
    Packed.run q' m a n N f = pack J A n act := by
  subst q' m N a
  rw [show f = (fun i => act (atIndex J A i)) from funext (fun i => matchAct i i rfl)]
  rfl

theorem collected [PrimeBase K] (Z : Kit K) (i : ℚ →+* K) (Q : DigitPrime ℚ)
    (hq : Q.q = q) (hh : Q.h = 1) (hv : Initial.height Q ≤ (43:ℕ)) (digits : NaturalDigits Q)
    (s : Scale Q.q sa) (P : Paired Z (ints i) Q.res G)
    {A : ℕ} (hb : s.b = base sa.J A) (n : ℕ) [NeZero n] (act : Slot q → Addend n)
    (passes : Verified Z Q s P.sheet A n act) :
    (pack sa.J A n act).Collected Z i Q P s (100*digitExponent+3) pad := by
  obtain ⟨hm,hn,short,ha⟩ := extent s hb
  obtain ⟨width,fit⟩ := setup Q hq hh hv s hb
  have hC : Q.C ≤ (43:ℕ) := (le_add_of_nonneg_left Q.c_pos.le).trans ((Initial.height_ge Q).trans hv)
  have huge : 1000000 ≤ Q.q := by rw [hq]; decide
  have len : s.N - s.m = count sa.J A := by rw [hn,hm]; rfl
  let pos : Fin (s.N-s.m) → Fin (count sa.J A) := Fin.cast len
  let f := fun k => act (atIndex sa.J A (pos k))
  have eq : Packed.run Q.q s.m (extraFor (Module.finrank ℚ ℚ) shift 1 43) n s.N f =
      pack sa.J A n act := by
    apply run_eq _ _ _ _ _ _ _ _ hq hm hn ha
    intro k j e
    exact congrArg (fun j => act (atIndex sa.J A j)) (show pos k = j from Fin.ext e)
  rw [← ha] at width fit
  rw [← eq,← ha]
  exact Packed.generated Z i P shift 43 digits huge hC s width fit short f
    (fun k => passes short k (pos k) rfl)

end ResidueGrowth.Ordinary
end
