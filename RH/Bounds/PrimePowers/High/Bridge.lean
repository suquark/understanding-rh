module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.ProductFormula
public import RH.Coefficients.Sectors.Defs
public import RH.Coefficients.Bose.Face
public import RH.Bounds.PrimePowers.Readout.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Coefficients.Sectors.Basic
public import RH.Coefficients.Sectors.Product
public import RH.Prices.Views.Restrictions
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
public import RH.Coefficients.Sectors.Geometric
public import RH.Bounds.PrimePowers.Sensors.Bose
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Bounds.PrimePowers.Sensors.Defs
import RH.Prices.Rules.Scale
public import RH.Bounds.PrimePowers.Gain.Statement
import RH.Bounds.PrimePowers.High.Once
import RH.Coefficients.Budgets.PhaseRates
import RH.Bounds.PrimePowers.Sensors.Mask
import RH.Bounds.PrimePowers.Gain.Thermal
import RH.Coefficients.Exchange.Defs
import RH.Coefficients.Phase.Defs
import RH.Coefficients.Phase.Charge
import RH.Bounds.PrimePowers.Gain.Path
import RH.Bounds.PrimePowers.Gain.Global
import RH.Bounds.PrimePowers.Readout.Change
import RH.Coefficients.Masks.Reindex
import RH.Primes.Bands.FrobAPI
import RH.Geometry.Approximation.Cut
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
import RH.Digits.Arithmetic.Defs
import RH.Coefficients.Bose.Basic
import RH.Digits.Arithmetic.Width
import RH.Bounds.PrimePowers.Readout.Read
import RH.Bounds.PrimePowers.Sensors.Read
import RH.Bounds.PrimePowers.Sensors.ProductFormula
import RH.Bounds.PrimePowers.Gain.Variation
import RH.Bounds.PrimePowers.Gain.Perturb
import RH.Geometry.Approximation.FinSup
import RH.Bounds.PrimePowers.Sensors.Fresh
public import Mathlib.Data.Nat.Log
public import RH.Bounds.PrimePowers.High.Schedule
import RH.Bounds.PrimePowers.High.Propagate
public import RH.Bounds.PrimePowers.High.Statement
import RH.Bounds.PrimePowers.High.Install
public import RH.Bounds.PrimePowers.High.Places
public import RH.Bounds.PrimePowers.High.ScheduleProof
public import RH.Bounds.PrimePowers.High.Tents
import RH.Bounds.PrimePowers.Low.Frob
import RH.Coefficients.Phase.Basic
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
import all RH.Bounds.PrimePowers.Gain.Global
import all RH.Bounds.PrimePowers.Gain.Perturb
import all RH.Bounds.PrimePowers.Sensors.Cost
import all RH.Bounds.PrimePowers.Sensors.Sensor
import all RH.Bounds.PrimePowers.Gain.Slices
import all RH.Bounds.PrimePowers.Gain.Variation

import all RH.Bounds.PrimePowers.Sensors.Fresh



/-!
# Evaluate a finite plan

First choose the primes and orders for each batch. For each added block
produce one integer threshold that works simultaneously for every
admissible global price. A plan is evaluated in installation order.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Filter NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
  {s : Scale q P}
  {V : View Plane L} {n : ℕ} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K}

/-- The ratio of the right endpoint to the left is at most four.
One rational mesh therefore works for every batch and every output. -/
private lemma row_fine (b : Batch) (r : Radius) {low high : ℚ}
    (hl : 0 < (low:ℝ)) (ht : (high:ℝ) = r.inner/2) :
    (b.right r-b.left r)/(rowCount low high + 1:ℝ) <
      b.left r * (min (low:ℝ) (r.inner/2)/2)/2 := by
  let w := min (low:ℝ) (r.inner/2)/2
  have hw : 0 < w := half_pos (lt_min hl (half_pos r.inner_pos))
  have nh : 6/w ≤ (rowCount low high:ℝ) := by
    have hn : 6/(min low high/2) ≤ (rowCount low high:ℚ) := Nat.le_ceil _
    have h := Rat.cast_le (K:=ℝ) |>.mpr hn
    push_cast at h
    rw [ht] at h
    exact h
  have rise := (div_lt_iff₀ hw).mp (nh.trans_lt (lt_add_one _))
  have len : b.right r-b.left r ≤ 3*b.left r := by
    linarith only [b.half_scale_le_left r,b.right_le r]
  rw [div_lt_iff₀ (by positivity : 0 < (rowCount low high:ℝ)+1)]
  apply len.trans_lt
  change _ < b.left r*w/2 * _
  linarith only [mul_lt_mul_of_pos_left rise (b.left_pos r)]

/-- The order depends on the prime and window, with zero for an unused prime. -/
@[expose] public def windowOrder (m : ℕ) (primary all : Finset Nat.Primes) (p : Nat.Primes) : ℕ :=
  if p ∈ primary then m else if p ∈ all then 1 else 0

/-- Use the bit length of ell instead of comparing log ell with exact cell boundaries.
In the arithmetic input the reciprocal diameter is the integer 4000*A. -/
@[expose] public def slots (A m ell : ℕ) : ℕ :=
  min (m^3) (4000*A * (Nat.log 2 ell + 1))

private lemma slots_mesh (r : Radius) (m ell : ℕ) {A : ℕ}
    (hd : 1 ≤ ((4000*A:ℕ):ℝ) * (2*r.inner)) (hell : 1 < ell)
    (hr : 1 ≤ r.inner * m) (hlog : Real.log ell ≤ 2 * (m:ℝ)^2) :
    Real.log ell ≤ 2 * r.inner * slots A m ell := by
  have hp : 0 < 2 * r.inner := by have := r.inner_pos; positivity
  have hb : Real.log ell ≤ (Nat.log 2 ell:ℝ) + 1 := by
    have hl : (ell:ℝ) ≤ 2^(Nat.log 2 ell + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ell).le
    have hx := Real.log_le_log (show 0 < (ell:ℝ) by exact_mod_cast Nat.zero_lt_of_lt hell) hl
    rw [Real.log_pow] at hx
    push_cast at hx
    exact hx.trans (mul_le_of_le_one_right (by positivity)
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  rw [slots, Nat.cast_min, mul_min_of_nonneg _ _ hp.le]
  refine le_min ?_ ?_
  · rw [Nat.cast_pow]
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (m:ℝ))]
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_comm (2 * r.inner)]
    exact hb.trans (le_mul_of_one_le_left (by positivity) hd)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
