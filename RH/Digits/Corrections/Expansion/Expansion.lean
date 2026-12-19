module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Rows.DigitOrder

public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Recovery.Splitting.Pad

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

/-! Fixed-length signed integer binary expansion via
`finFunctionFinEquiv`. Use one negative sign weight and the ordinary unsigned low bits.
-/

@[expose] public def digit (n x : ℕ) : Fin n → Fin 2 :=
  finFunctionFinEquiv.symm ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

private theorem sum_digit {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ i : Fin n, ((digit n x i).val : ℤ) * 2 ^ i.val = x := by
  have h : ∑ i : Fin n, (digit n x i).val * 2 ^ i.val = x := by
    rw [← finFunctionFinEquiv_apply, digit, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hx
  exact_mod_cast h

/-- Add the sign modulus only on the negative half. -/
@[expose] public def residue (n : ℕ) (x : ℤ) : ℕ :=
  (if x < 0 then x + 2 ^ n else x).toNat

@[expose] public def complement {n : ℕ} (x : ℤ) : Option (Fin n) → Fin 2
  | none => if x < 0 then 1 else 0
  | some i => digit n (residue n x) i

@[expose] public def weight {n : ℕ} : Option (Fin n) → ℤ
  | none => -(2 ^ n)
  | some i => 2 ^ i.val

private theorem weight_abs {n : ℕ} (i : Option (Fin n)) : |weight i| ≤ 2 ^ n := by
  cases i with
  | none => simp [weight]
  | some i =>
    rw [weight, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) i.isLt.le

private theorem sum_complement {n : ℕ} (x : ℤ) (hx : |x| < 2 ^ n) :
    ∑ i : Option (Fin n), ((complement x i).val : ℤ) * weight i = x := by
  have h := abs_lt.mp hx
  have hr : residue n x < 2 ^ n := by
    have hi : (residue n x : ℤ) < 2 ^ n := by unfold residue; split <;> omega
    exact_mod_cast hi
  rw [Fintype.sum_option]
  simp only [complement, weight, sum_digit hr]
  unfold residue
  split <;> simp <;> omega

open NumberField Filter Real

public section

/-- The sign position precedes the 2B ordinary digits. -/
abbrev Places (B : ℕ) := Option (Fin (2 * B))

@[expose] def readInteger (B : ℕ) (i : Places B) (x : ℤ) : ℕ :=
  (complement x i).val

@[expose] def masked (B : ℕ) (i : Places B) (x β pad : ℤ) : ℤ :=
  β * (readInteger B i x : ℤ) + pad

@[expose] def maskOrder {X : Type} (order : DigitOrder X) (n B : ℕ) :=
  order.pair ((DigitOrder.fin n).pair ((DigitOrder.optional (2*B)).pair (DigitOrder.fin B)))

@[expose] def intervals (q m B u : ℕ) (i : Fin B) : Finset (ℚ × ℚ) :=
  let v : ℚ := 16 ^ i.val / u * (1 / (10 * (q:ℚ) * ↑(4 * m * B))) / 8
  {(v,(q:ℚ)*v)}

noncomputable def readBit (K : Type) [Field K] [NumberField K] [IntegralChart K]
    (B : ℕ) (i : Places B) (x : 𝓞 K) : 𝓞 K :=
  (readInteger B i (chartIntegral K x) : 𝓞 K)

noncomputable def coeff (K : Type) [Field K] [NumberField K] (B : ℕ) (i : Places B) : 𝓞 K :=
  (weight i : 𝓞 K)

theorem masked_ok {K : Type} [Field K] [NumberField K] [IntegralChart K]
    (B : ℕ) (i : Places B) (x β pad : 𝓞 K) :
    chartIntegral K (β * readBit K B i x + pad) =
      masked B i (chartIntegral K x) (chartIntegral K β) (chartIntegral K pad) := by
  rw [map_add,map_mul,readBit,map_natCast]
  rfl

theorem masked_cast {K : Type} [Field K] [NumberField K] [IntegralChart K]
    (B : ℕ) (i : Places B) (x β pad : 𝓞 K) :
    (masked B i (chartIntegral K x) (chartIntegral K β) (chartIntegral K pad) : 𝓞 K) =
      β * readBit K B i x + pad := by
  rw [← masked_ok,chart_cast]

/-- All positions, digits and coefficients are fixed. Only their size
and correctness require the width hypothesis. -/
structure Expansion (K : Type) [Field K] [NumberField K] [IntegralChart K] (B : ℕ) : Prop where
  bits (i x) : readBit K B i x = 0 ∨ readBit K B i x = 1
  card_le : Fintype.card (Places B) ≤ B ^ 3
  rep (x : 𝓞 K) (hx : WidthLE x B) : ∑ i, coeff K B i * readBit K B i x = x
  width (i) : WidthLE (coeff K B i) ((B : ℝ) ^ 2)

/-- Bit expansion of one integer coordinate, with one negative sign weight. -/
theorem expansion_from (K : Type) [Field K] [NumberField K] [IntegralChart K] {U B : ℕ}
    (hU : widthCoordCost K ≤ U) (hfield : Fan.fieldCut K U ≤ B) :
    Expansion K B := by
  classical
  let C := widthCoordCost K
  have hl : (7 : ℝ) / 12 ≤ log 2 := by
    have h₁ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    have hc : log ((3 : ℝ) / 2) + log ((4 : ℝ) / 3) = log 2 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at h₁ h₂
    linarith
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hB : exp (B + C) < 2 ^ (2 * B) ∧
      2 * B + 1 ≤ B ^ 3 ∧
      2 ^ (2 * B) ≤ exp ((B : ℝ) ^ 2 - C) := by
    have h₃ := le_trans (by decide : 3 ≤ 10000) ((Fan.fieldCut_lower K U).trans hfield)
    have hcut : 6 * U + 1 ≤ B :=
      le_trans (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) hfield
    have hC : 6 * C + 1 ≤ B := by
      have hc : 6 * (U:ℝ) + 1 ≤ B := by exact_mod_cast hcut
      exact le_trans (by unfold C; gcongr) hc
    have hb : 3 ≤ (B : ℝ) := by exact_mod_cast h₃
    refine ⟨?_, ?_, ?_⟩
    · rw [← lt_log_iff_exp_lt (by positivity), log_pow]
      push_cast
      nlinarith
    · exact (show 2*B+1 ≤ B^2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) (by decide))
    · rw [← log_le_iff_le_exp (by positivity), log_pow]
      push_cast
      nlinarith

  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    unfold readBit readInteger
    generalize complement (chartIntegral K x) i = z
    fin_cases z <;> simp
  · simpa [Places] using hB.2.1
  · intro x hx
    have h : |chartIntegral K x| < 2 ^ (2*B) := by
      exact_mod_cast (hx.coord.trans_lt hB.1)
    apply (chartIntegral K).injective
    unfold coeff readBit readInteger
    rw [map_sum]
    simpa only [map_mul, map_intCast, map_natCast, Int.cast_id, mul_comm] using
      sum_complement (chartIntegral K x) h
  · intro i
    rw [← sub_add_cancel ((B : ℝ) ^ 2) C]
    refine WidthLE.of_coord (le_trans ?_ hB.2.2)
    rw [coeff,map_intCast, Int.cast_id]
    exact_mod_cast weight_abs i

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
