import RH.Bounds.PrimePowers.Readout.BinaryRows
import RH.Bounds.PrimePowers.Schedule.BinomialTerminal

/-! Each interval supplies all its own auxiliary digits. Every output
uses one arithmetic row throughout positions 0 through w-1. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness Primes
open Disk.Binary Disk.Binary.Sensor RampSingleBand
open scoped Classical RealInnerProductSpace
open RampBand

namespace UniformDigits.BinomialRead

lemma Intervals.bit_wire (A : Intervals) (k : A.Key) (j : ℕ) :
    FitsWire (A.tent j k).mask (scaled ((A.tent 0 k).head ()).pair (2^j))
      (A.tent 0 k).row.pair := by
  refine ⟨-(A.h*A.a j k),?_,⟨⟨inferInstanceAs (Unique Unit)⟩,fun _ => rfl,fun _ => rfl,
    fun _ => inferInstanceAs (IsEmpty Empty)⟩⟩
  change -(A.h*A.a j k) ≤ ((2^j:ℕ):ℝ)* -(A.h*A.a 0 k)
  rw [a_zero,a,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma output_wire (H : ℕ) :
    SingleWire (outputMask H) (outputPower (seed H)) ⟨0,seed H/64⟩ :=
  ⟨⟨inferInstanceAs (Unique Unit)⟩,fun _ => rfl,fun _ => rfl,
    fun _ => inferInstanceAs (IsEmpty Empty)⟩

namespace Rows
variable {ι L : Type} [Fintype ι] (A : ι → Intervals)
  (n w H : ℕ) (V : View Plane L) (x : ι → L → ℤ) (y : Fin n → L → ℤ)

theorem fit (held : ∀ u, V.center.Holds ((A u).U • axis) (x u)) :
    Fits V (inputs A x) y (mask A n w H)
      (signal A n w x y ∘ Sigma.fst) (number A n w ∘ Sigma.fst) w H := by
  rintro ⟨⟨i,d⟩|⟨r,d⟩,k⟩
  · exact Or.inl ⟨⟨i,k⟩,(),rfl,held i,(mul_pos (A i).hpos ((A i).right k)).le,
      (A i).bit_wire k d⟩
  · exact Or.inr ⟨r,rfl,d.isLt.le,output_wire H⟩

variable [Fintype L]

theorem install {J t : ℕ} {outer core B : Band}
    (initial : Initial J t outer core B) (ready : Ready J t core B H)
    (hj : 100000 ≤ J) (sz : BinaryExchange.Bounds J t extra)
    {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
    {ρ : ℝ}
    (input : BinaryExchange.Supply (m J t) core V (inputs A x)
      (fun a e => (y a e:𝓞 ℚ)) ρ)
    (cost : Shared Z i V (inputs A x) (n*((m J t:ℝ)^2*(b t:ℝ)^60)))
    (hw : ∀ a e, 0 ≤ y a e ∧ y a e < 2^(m J t+extra))
    (held : ∀ u, V.center.Holds ((A u).U • axis) (x u)) :
    let w := m J t+extra
    ∀ᶠ τ : ℝ in atTop, Costs (plus Z)
      (rate (ints i) V (mask A n w H)
        (letters (𝓞 ℚ) (signal A n w x y ∘ Sigma.fst) (number A n w ∘ Sigma.fst)) τ)
      (point i V (inputs A x) τ) (2*n+1/4) := by
  let w := m J t + extra
  exact install_binomial initial ready hj sz Z i y input cost hw
    (mask A n w H) (signal A n w x y ∘ Sigma.fst) (number A n w ∘ Sigma.fst)
    (fit A n w H V x y held)

end Rows
end UniformDigits.BinomialRead
end
