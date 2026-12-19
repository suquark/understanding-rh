import RH.IntegerTest.Assembly.ResolveTable
import RH.Geometry.Reflection.Length.MirrorProgram

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness
open DigitSum Resonance
open ResidueGrowth
namespace ResidueGrowth.Ordinary

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K)
  (i : ℚ →+* K) (w : ℚ ≃+* K) {Ω : Type*} {G : Filter Ω}
  {Q : DigitPrime ℚ} {sa : ScaleParams} {A n : ℕ}
attribute [local instance] rationalChart

open PriceDescent.Window ExactPrice.Residue.Room.Length
attribute [local instance] mainQ

def copies (j A : ℕ) : ℕ := block q (length j A) (depth j A) shift

theorem copies_pos (j A : ℕ) : 0 < copies j A :=
  block_pos q (length j A) (depth j A) shift

theorem copies_ok {q' : ℕ} [Fact q'.Prime] (hq : q' = q)
    (s : Scale q' sa) (hb : s.b = base sa.J A) (J : Ice G (ZMod q')) :
    DigitNeeds s shift (copies sa.J A) J := by
  subst q'
  have hm : s.m = length sa.J A := by rw [s.m_eq,hb]; rfl
  have hN : s.N = depth sa.J A := by rw [Scale.N,hm,hb]; rfl
  rw [copies,← hm,← hN]
  exact block_ok s shift J

def single (j A : ℕ) (e : Expression j A) :=
  printed j A (copies j A) e

end ResidueGrowth.Ordinary
end
