import RH.Bounds.PrimePowers.Readout.BinaryIntervals
import RH.Bounds.PrimePowers.Readout.DenseSite
import RH.Bounds.PrimePowers.Sensors.RampBandBase

/-! Each bit uses all the intervals of the integer that supplies it.
For an output it suffices to keep a single row per bit. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Primes Real NumberField RampBand
open scoped Classical RealInnerProductSpace
namespace UniformDigits.BinomialRead

def outputMask (H : ℕ) : Mask where
  Y := Unit
  I := Unit
  J _ := Empty
  head _ := ⟨(1/4 : ℝ) • axis,-(seed H/64)⟩
  row _ := ⟨0,seed H/64⟩
  side _ i := i.elim
  head_lt _ _ := show -(seed H/64) < seed H/64 by linarith only [seed_pos H]
  side_lt _ i := i.elim

namespace Rows
variable {ι L : Type} (A : ι → Intervals) (n w : ℕ)

abbrev Bit := (Σ i, Fin (A i).e) ⊕ Fin n × Fin w
def Keys : Bit A n w → Type := Sum.elim (fun p => (A p.1).Key) (fun _ => Unit)

instance finite (i : Bit A n w) : Fintype (Keys A n w i) := by
  cases i <;> simp only [Keys,Sum.elim_inl,Sum.elim_inr] <;> infer_instance

abbrev Index := Σ i, Keys A n w i

def site : Bit A n w → Plane :=
  Sum.elim (fun p => (A p.1).V • axis) (fun _ => outputSite)
def number : Bit A n w → ℕ := Sum.elim (fun p => p.2.val) (fun p => p.2.val)
def signal (x : ι → L → ℤ) (y : Fin n → L → ℤ) : Bit A n w → L → ℤ :=
  Sum.elim (fun p => x p.1) (fun p => y p.1)
def mask (H : ℕ) : Index A n w → Mask
  | ⟨.inl ⟨i,d⟩,k⟩ => ((A i).tent d k).mask
  | ⟨.inr _,_⟩ => outputMask H

end Rows
end UniformDigits.BinomialRead
end
