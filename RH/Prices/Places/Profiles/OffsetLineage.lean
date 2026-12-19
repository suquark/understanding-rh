module
public import RH.Prices.Places.Profiles.OffsetSlope
import all RH.Prices.Places.Profiles.OffsetSlope
public import RH.Digits.Recovery.Low.LowPoints
public import RH.Bounds.PrimePowers.High.Schedule
public import RH.Bounds.PrimePowers.High.Install
public import RH.Bounds.PrimePowers.Low.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Compare the rational slopes with the low sensors and the high
installation routine used at the paired digit endpoint. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
namespace ExactPrice.Offset

open NumberField Primes
namespace Slopes

def lowStep (b J C : ℕ) : ℚ := 1 / ((b:ℚ) * ((b:ℚ)^(J*C))^3)

theorem lowStep_cast (b J C : ℕ) :
    (lowStep b J C:ℝ) = 1/((b:ℝ)*((b:ℝ)^(J*C))^3) := by
  simp [lowStep]

theorem highStep_cast (P : ScaleParams) {A : ℕ} (ha : 0 < A)
    (h : P.c = 1/(2*A)) : ((32*A:ℚ) : ℝ) = 4/(High.radius P).outer := by
  have pos : (1:ℝ) ≤ A := by exact_mod_cast ha
  have e : P.c/4 ≤ 1/4 := by
    rw [h]
    gcongr
    exact div_le_self (by norm_num) (by linarith)
  change _ = 4 / min (1/4) (P.c/4)
  rw [min_eq_right e,h]
  push_cast
  field_simp
  norm_num

variable {R L : Type} {S T : Sensors R L}

abbrev Family (S : Sensors R L) := ∀ j, Slopes (S.tent j)

def append (a : Family S) (b : Family T) : Family (S ++ T) :=
  fun i => Sum.rec a b i

def reduce (a : Family S) (x : S.I → ℝ) : Family (S.lower x) :=
  fun i => (a i).lower (x i)

end Slopes
end ExactPrice.Offset
end

section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
namespace ExactPrice.Offset

open NumberField Primes
namespace Slopes

variable {Q : DigitPrime ℚ} {E ι : Type} [Fintype ι] {L : Band}
    {lows : ι → Low Q E}

def from_low (r : LowSensors.Resolution) (points : LowPoints L lows)
    (b J C : ℕ) (step : r.η = 1/((b:ℝ)*(b^(J*C))^3)) :
    Family (r.sensors lows) :=
  fun ij => low r (lows ij.1).v_pos ij.2 (lowStep b J C) (points.speed ij.1)
    ((lowStep_cast b J C).trans step.symm) (points.height ij.1)

variable {P : ScaleParams} {A n : ℕ} (ha : 0 < A) (h : P.c = 1/(2*A))
    (y : Fin n → E → 𝓞 ℚ)

def from_high (block : High.Block) : Family (High.fresh (High.shape (High.radius P)) y block) :=
  fun i => high _ (block.get i.1) (32*A) (highStep_cast P ha h)

end Slopes
end ExactPrice.Offset
end
