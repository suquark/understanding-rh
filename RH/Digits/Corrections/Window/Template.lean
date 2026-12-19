module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Window.Definitions
public import RH.Digits.Corrections.Window.Span
public import RH.Digits.Corrections.Window.Counting

/-!
# The bit identity and correction template

We derive the bit identity using a Pascal recurrence in place of explicit coefficients.
Writing `M` for the idempotent bit matrix, `D` for insertion of a bit slot,
`E` for the polarized exponential and `U` for the inverse fast factor at speed `a`,
set

```
  H(i,j) = [(D^j U) E]_i          f(i,j) = H(i,j) M
```

where `[_]_i` takes the coefficient at `i` bit slots. As `D E = E M`, we have

```
  H(i+1,j) = H(i,j+1) + f(i,j)
  f(i+1,j) = f(i,j+1) + f(i,j).
```

Using the second identity:

* Expand `M = f(0,0)` up to the diagonal `i+j=2k-3`.
* If `j ≥ k-1`, expand `f(i,j)` going down in `i`, to the axis `i=0`, staying in
  `j ≥ k-1` and `i+j < 2k`. On this axis `f(0,j) = [U]_j M`.
* Similarly if `i ≥ k-1` expand to the axis `j=0`. Now

```
  f(i,0) = H(i,0) - [U]_i (1-M)
```

since `H(i,j)(1-M)` is constant on diagonals, by the first recurrence. And
`H(i,0) = [U E]_i` is a slow coefficient.

This expresses `M` using only slow coefficients and the terms `[U]_i`, `[U]_i M` for
`k-1 ≤ i < 2k`. Applying the spanning results gives the desired correction template.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

@[expose] public section
namespace Weights
variable {B : ℕ}

/-- Continue from the diagonal by Pascal recursion until the first index vanishes. -/
def right (m : ℕ) : ℕ → ℕ → Term B → ℤ
  | 0, j => upper m true j
  | i+1, j => right m i (j+1) + right m i j

/-- Continue until the second index vanishes. At j=0 the slow part
needs no correction. -/
def left (m : ℕ) : ℕ → ℕ → Term B → ℤ
  | i, 0 => 0 - (upper m false i - upper m true i)
  | i, j+1 => left m (i+1) j - left m i j

def diagonal (m k : ℕ) : ℕ → ℕ → ℕ → Term B → ℤ
  | 0, i, j => if k ≤ i+1 then left m i j else right m i j
  | n+1, i, j => diagonal m k n (i+1) j - diagonal m k n i (j+1)

end Weights

/-- All branch decisions use slot counts or coefficients of the given term. -/
def coefficient (B m k : ℕ) (e : Term B) : ℤ :=
  Weights.diagonal m k (2*k-3) 0 0 e
end

open Weights

variable {C : Type u} [Fintype C] [DecidableEq C]

namespace Problem

noncomputable section

variable (q : Problem C)

private def bit : q.Family :=
  fun x => x.T .bit

private theorem bit_idem : q.bit * q.bit = q.bit :=
  funext fun x => x.data.idem

private def H (i j : ℕ) : q.Family :=
  fun x => coeff (Multiset.replicate i .bit)
    ((D .bit)^[j] (fast q.t q.a x.T) * expo x.T)

private def f (i j : ℕ) : q.Family := q.H i j * q.bit

private theorem H_step (i j : ℕ) :
    q.H (i + 1) j = q.H i (j + 1) + q.f i j := by
  funext x
  rw [H, Multiset.replicate_succ, ← coeff_D, D_mul, D_expo x.comm, ← mul_assoc, map_add,
      coeff_mul_const, Pi.add_apply, H, Function.iterate_succ_apply']
  rfl

private theorem f_step (i j : ℕ) :
    q.f (i + 1) j = q.f i (j + 1) + q.f i j := by
  rw [f, H_step, add_mul, f, mul_assoc, bit_idem]
  rfl

private theorem H_diagonal (i j : ℕ) :
    q.H i j * (1 - q.bit) = q.H 0 (i + j) * (1 - q.bit) := by
  induction i generalizing j with
  | zero => rw [zero_add]
  | succ i ih =>
    rw [H_step, add_mul, ih, Nat.add_right_comm, Nat.add_assoc, f, mul_assoc,
        mul_sub q.bit 1, mul_one, bit_idem, sub_self, mul_zero, add_zero]

private theorem f_axis (i : ℕ) : q.f i 0 = q.H i 0 - (q.H 0 i - q.f 0 i) := by
  have e := q.H_diagonal i 0
  rw [Nat.add_zero, mul_sub, mul_one, mul_sub, mul_one] at e
  rw [f, f, ← e, sub_sub_cancel]

private theorem H_zero (j : ℕ) (x : q.Test) :
    q.H 0 j x = coeff (Multiset.replicate j .bit) (fast q.t q.a x.T) := by
  simp [H, coeff_empty_iterate_D]

private theorem good_f_zero (j : ℕ) (hj : q.k ≤ j + 1) (h : j < 2 * q.k) :
    q.Good (3 * q.k) (q.f 0 j) (upper q.m true j) := by
  apply (q.good_fast true j hj h).congr
  intro x
  rw [f, Pi.mul_apply, H_zero]
  rfl

private theorem good_slow (i n : ℕ) (hi : q.k ≤ i + 1) (h : i < 2 * q.k) :
    q.Good n (q.H i 0) 0 := by
  apply good_of_err
  intro x
  apply AddSubgroup.mem_sup_right
  constructor
  · apply x.p.mono h.le le_rfl
    have hs := scored_slowFactor q.t q.a (test_scored x.data) (Multiset.replicate i .bit)
    change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ x.p.grade i 0
    simpa [pathGrade] using hs
  · have hs : q.H i 0 x ∈ slope .slow q.t q.a i := by
      change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ _
      simpa using onSide_slowFactor q.t q.a x.T (Multiset.replicate i .bit)
    intro u v huv
    left
    have hlt : q.t u - q.t v < (i : ℝ) * q.a :=
      allows_of_mem_slope hs (by have := q.hk;have := q.k_eq;omega) huv
    exact hlt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) q.ha.le)

private theorem good_f_right (i j : ℕ) (hj : q.k ≤ j + 1) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + i) (q.f i j) (Weights.right q.m i j) := by
  induction i generalizing j with
  | zero => rw [Weights.right]; exact good_f_zero q j hj (by omega)
  | succ i ih =>
    rw [f_step,Weights.right]
    exact (ih (j + 1) (by omega) (by omega)).add (ih j hj (by omega))

private theorem good_f_left (i j : ℕ) (hi : q.k ≤ i + 1) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + 2 + j) (q.f i j) (Weights.left q.m i j) := by
  induction j generalizing i with
  | zero =>
    rw [f_axis, Nat.add_zero, Weights.left]
    rw [Nat.add_zero] at h
    exact (good_slow q i (3 * q.k + 1) hi h).sub
      (((q.good_fast false i hi h).congr (g := q.H 0 i) (by
        intro x; simp [H_zero, tailBit])).sub (good_f_zero q i hi h))
  | succ j ih =>
    rw [eq_sub_of_add_eq (f_step q i j).symm, Weights.left]
    exact (ih (i + 1) (by omega) (by omega)).sub (ih i hi (by omega))

private theorem good_f (i j n : ℕ) (h : i + j + n + 3 = 2 * q.k) :
    q.Good (4 * q.k + n) (q.f i j) (diagonal q.m q.k n i j) := by
  induction n generalizing i j with
  | zero =>
    rw [diagonal]
    split_ifs with hi
    · exact (good_f_left q i j hi (by omega)).mono (by omega)
    · exact (good_f_right q i j (by omega) (by omega)).mono (by omega)
  | succ n ih =>
    rw [eq_sub_of_add_eq' (f_step q i j).symm,diagonal]
    exact (ih (i + 1) j (by omega)).sub (ih i (j + 1) (by omega))

private theorem good_bit : q.Good (6 * q.k) q.bit (coefficient q.B q.m q.k) := by
  unfold coefficient
  have := q.hk
  have h2 := q.k_eq
  apply ((good_f q 0 0 (2 * q.k - 3) (by omega)).mono (n' := 6 * q.k) (by omega)).congr
  intro x
  simp [f, H_zero]

private theorem to_template (hcard : (balancedTable q.m q.k q.B).card ≤
    (2 * q.k + 1) ^ (q.B + 4)) :
    (balancedTable q.m q.k q.B).card ≤ (2 * q.k + 1) ^ (2 * q.B + 4) ∧
    (∀ e ∈ balancedTable q.m q.k q.B, Term.Bounds q.m q.k e) ∧
    (∀ e, (coefficient q.B q.m q.k e).natAbs ≤ 2 ^ (12 * q.k)) ∧
    ∀ {R : Type v} [Ring R] (T : Letter q.B → Matrix C C R),
      Criterion q.t q.a q.b q.m q.k T (∑ e ∈ balancedTable q.m q.k q.B,
        coefficient q.B q.m q.k e • e.eval q.t q.a q.b T) := by
  obtain ⟨hc, herr⟩ := good_bit.{u, v} q
  refine ⟨hcard.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun e h => ((q.mem_terms e).mp h).1, fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro R _ T p test
  let x : q.Test := ⟨R, T, p, test⟩
  obtain ⟨z, hz, y, hy, heq⟩ := AddSubgroup.mem_sup.mp (herr x)
  refine ⟨z, hz, y, hy.1, heq.symm, ?_⟩
  intro i j hij
  have := q.hk
  have h := allows_of_mem_slope hy.2 (by omega) hij
  simpa [Side.allows] using h

end

end Problem

/-- The explicit single-window correction template. The displacement span bound ensures
that sufficiently high coefficients above the window vanish. -/
public theorem hasTemplate {t : C → ℝ} {a b : ℝ} {B m k : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hk : k = 4 * m * B) (ha : 0 < a) (hab : a ≤ b)
    (hspan : ∀ i j, t i - t j < (2 * (m : ℝ) * B) * b) :
    (balancedTable m k B).card ≤ (2 * k + 1) ^ (2 * B + 4) ∧
    (∀ e ∈ balancedTable m k B, Term.Bounds m k e) ∧
    (∀ e, (coefficient B m k e).natAbs ≤ 2 ^ (12 * k)) ∧
    ∀ {R : Type v} [Ring R] (T : Letter B → Matrix C C R),
      Criterion t a b m k T (∑ e ∈ balancedTable m k B, coefficient B m k e • e.eval t a b T) := by
  have hBk : B ≤ k := by
    rw [hk]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm)
  have hkpos := hB.trans_le hBk
  obtain ⟨hmem, hcard⟩ := balancedTable_spec m k hkpos (show B ≤ 2 * k by omega)
  let q : Problem C :=
    { t, a, b, ha, hab, B, m, k, hm
      hk := hkpos
      hk' := by rw [hk, ← mul_assoc, ← mul_assoc]; rfl
      span := by simpa using hspan
      mem_terms := hmem }
  exact q.to_template hcard

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
