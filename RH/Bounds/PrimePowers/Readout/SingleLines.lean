import RH.Bounds.PrimePowers.Readout.SingleSensor
import RH.Digits.Multiplicity.WeightPaidTag

/-! The observation in a lane is shared by all the choices of signs
and slots at that position. Every position uses the same radius. -/
noncomputable section
namespace UniformDigits.Whole.End.Single
open BinaryCompute OAI.NumberTheory.ExtendedRiemannHypothesis Primes NumberField
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable (v : Params) (n : ℕ) {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

theorem first {l : ℝ} (hl : l ∈ core.carrier) (w : FinPlace ℚ) :
    Tag.First v n (proj v n) (table v n) (masks v n reg) w l (rad v) := by
  intro j b k r
  exact Tag.individual (proj v n j) (raw_le v n j) b k r w
    (at_sensor v n reg hl w (j,r))

theorem lines : BinaryTag.Lines v.m core (table v n) (masks v n reg)
    (y v n) (rad v) :=
  Tag.lines fun _ hl w _ => first v n reg hl w

end UniformDigits.Whole.End.Single
end
