module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.Width

/-!
# Generator and representative estimates for the digit prime

If `i*t ≤ j`, `P.quotPow j i t` is the integral quotient
of the digit lift at j by the t-th power of the divisor at i.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma q_pos : 0 < P.q := P.prime_q.pos

lemma q_one_lt : 1 < P.q := P.prime_q.one_lt

lemma c_pos : 0 < P.c :=
  div_pos (Real.log_pos (by exact_mod_cast P.q_one_lt))
    (by exact_mod_cast Module.finrank_pos)

lemma width_rep (j) (x) : WidthLE (P.rep j x) (j * P.c + P.C) :=
  P.width_rep' j x

lemma width_repOne (x) : WidthLE (P.repOne x) (P.c + P.C) := by
  unfold repOne
  exact (P.width_rep 1 _).mono (by simp)

lemma width_β (j) : WidthLE (P.β j) (j * P.c + P.C) :=
  P.width_β' j

lemma width_α : WidthLE P.α (P.c + P.C) := P.width_α'

lemma width_step (j : ℕ) : WidthLE (P.step j) (j * P.c + P.C) := P.width_step' j

lemma β_lower (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp (j * P.c - P.C) ≤ ‖σ (P.β j)‖ :=
  P.β_lower' j σ

lemma β_ne_zero (j) : P.β j ≠ 0 := by
  intro h
  have hm : ((P.q^j:ℕ) : 𝓞 K) ∈ RingHom.ker (P.red 1) ^ j := by
    rw [← P.ker_red, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  have hd := Ideal.mem_span_singleton.mp (P.cover_β j hm)
  rw [h,zero_dvd_iff] at hd
  exact Nat.cast_ne_zero.mpr (pow_ne_zero j P.prime_q.ne_zero) hd

/-- A block divisor to the t-th power divides every lift of the j-th layer. -/
lemma β_pow_dvd_step {i j t : ℕ} (h : i * t ≤ j) : P.β i ^ t ∣ P.step j := by
  have hx : P.step j ∈ RingHom.ker (P.red 1) ^ j := by
    have hz : P.red (j+1) (P.step j - (P.q^j : ℕ)) = 0 := by
      rw [map_sub,step,P.red_rep,map_natCast,sub_self]
    have hd : P.step j - (P.q^j : ℕ) ∈ RingHom.ker (P.red 1) ^ (j+1) := by
      rw [← P.ker_red, RingHom.mem_ker]
      exact hz
    have hq : ((P.q^j : ℕ) : 𝓞 K) ∈ RingHom.ker (P.red 1) ^ j := by
      rw [← P.ker_red, RingHom.mem_ker, map_natCast,ZMod.natCast_self]
    exact (RingHom.ker (P.red 1) ^ j).sub_mem_iff_left hq |>.mp (Ideal.pow_le_pow_right (Nat.le_succ _) hd)
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  exact (pow_le_pow_left' (P.cover_β i) t) (by rw [← pow_mul]; exact Ideal.pow_le_pow_right h hx)

/-! ### Exact division by generator powers -/

open Classical in
/-- Division by `β_i ^ t`, exact for divisible inputs (zero otherwise). -/
def divPow (i t : ℕ) (x : 𝓞 K) : 𝓞 K :=
  if h : P.β i ^ t ∣ x then Classical.choose h else 0

lemma mul_divPow {i t} {x} (h : P.β i ^ t ∣ x) :
    P.β i ^ t * P.divPow i t x = x := by
  rw [divPow, dite_eq_left h]
  exact (Classical.choose_spec h).symm

/-- A width bound after division by a generator power.
If division wasn't exact, the result holds trivially since the function returned zero. -/
lemma width_divPow (i t) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.divPow i t x) (h - t * (i * P.c - P.C)) := by
  by_cases hd : P.β i ^ t ∣ x
  · intro σ
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (P.β_lower i σ) _) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, P.mul_divPow hd]
    exact hx σ
  · rw [divPow, dite_eq_right hd]
    exact WidthLE.zero

/-- Divide the layer coefficient by a power of a block generator. -/
def quotPow (j i t : ℕ) : 𝓞 K :=
  P.divPow i t (P.step j)

lemma mul_quotPow {i j t} (h : i * t ≤ j) :
    P.β i ^ t * P.quotPow j i t = P.step j :=
  P.mul_divPow (P.β_pow_dvd_step h)

lemma quotPow_mul {i j t} (h : i * t ≤ j) :
    P.quotPow j i t * P.β i ^ t = P.step j := by rw [mul_comm, P.mul_quotPow h]

lemma width_quotPow (j i t) :
    WidthLE (P.quotPow j i t) (j * P.c - t * (i * P.c) + (t + 1) * P.C) :=
  (P.width_divPow i t (P.width_step j)).mono (le_of_eq (by ring))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
