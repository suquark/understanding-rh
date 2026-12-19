import RH.Digits.Slot.RawPulse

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
attribute [local instance] mainQ

/-- Only the four integers in the slot enter the late circuit.
The prime in its type is an index. -/
def atPrime {q' : ℕ} (c : Slot q') : Slot q := ⟨c.j,c.early,c.B,c.k⟩

private theorem slot_refl (c : Slot q) (n : ℕ) [NeZero q] :
    c = atPrime c ∧ @lowAdd q (inferInstance) n c = lowAdd n c := by
  cases c
  exact ⟨rfl,rfl⟩

theorem identify_slot {q' J A m N : ℕ} [NeZero q'] (hq : q' = q)
    (hm : m = length J A) (hN : N = depth J A)
    (i : Fin (N-m)) (j : Fin (count J A)) (eq : i.val = j.val) (n : ℕ) :
    atIndex J A j = atPrime (pulse q' m N i) ∧
      lowAdd n (atIndex J A j) = lowAdd n (pulse q' m N i) := by
  subst q' m N
  have e : i = j := Fin.ext eq
  subst j
  exact slot_refl (atIndex J A i) n

def Late (Z : Kit K) (Q : DigitPrime ℚ) (s : Scale Q.q sa)
    (J : Ice G (ZMod Q.q)) (n : ℕ) (high : Slot q → Addend n) : Prop :=
  ∀ (h : shift < s.m) (i : Fin (s.N-s.m)), ¬ (position s h i).low →
    (high (atPrime (pulse Q.q s.m s.N i))).Covers Z Q digitExponent (position s h i) J

omit [NumberField K] in
theorem verified (Z : Kit K) (Q : DigitPrime ℚ) (J : Ice G (ZMod Q.q))
    (hq : Q.q = q) (hv : Initial.height Q ≤ (43:ℕ)) (digits : NaturalDigits Q)
    (s : Scale Q.q sa) {A : ℕ} (hb : s.b = base sa.J A)
    (n : ℕ) (hn : 0 < n) (price : PriceAt Q J) (step : ReadStep Q J)
    (fee : DigitNeeds s shift n J) (high : Slot q → Addend n)
    (late : Late Z Q s J n high) :
    Verified Z Q s J A n (dispatch n high) := by
  have hj : 0 < sa.J := lt_of_lt_of_le (by decide : 0 < 100000) sa.J_large
  have bound : 43 ≤ s.b := by rw [hb]; exact (buffer_ok hj).2
  obtain ⟨hm,hN,_⟩ := extent s hb
  intro h i j eq
  obtain ⟨name,early⟩ := identify_slot hq hm hN i j eq n
  have dec : (atIndex sa.J A j).early = true ↔ (position s h i).low := by
    rw [name]
    exact decide_eq_true_iff
  by_cases flag : (position s h i).low
  · rw [dispatch,ite_eq_left (dec.mpr flag),early]
    exact low_run Z Q J hq hv digits s bound h i flag n hn price step (fee _ rfl)
  · rw [dispatch, ite_eq_right (mt dec.mp flag),name]
    exact late h i flag

end ResidueGrowth.Ordinary
end
