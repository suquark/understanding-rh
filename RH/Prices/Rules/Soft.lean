module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.Defs
public import Mathlib.Topology.Order.WithTop

/-!
# Logarithms of nonnegative coefficients

We use `⊥` for the logarithm of zero. The exponential identifies this
value with zero, so a product of coefficients still gives a sum of prices.
Positive rescaling preserves strict comparisons, including at `⊥`.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

/-! ## Logarithm -/

variable {a b : ℝ}

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]

lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab

lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]

/-! ## Scaling -/

@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl

/-- Not simp, to avoid introducing multiplication on `WithBot ℝ` via `WithBot.coe_mul`. -/
lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl

attribute [local simp] scaleBot_coe

@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0

lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

/-! ## Basic soft maximum identities -/

end OAI.NumberTheory.ExtendedRiemannHypothesis
