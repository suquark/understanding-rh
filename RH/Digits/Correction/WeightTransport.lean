import RH.Digits.Correction.WeightTransportDefs
import RH.Digits.Rows.WeightProgram

/-! Translating by Γx leaves −A. Restoring only the first h powers of A
leaves exactly the negative tail, which uses earlier rows. -/
namespace UniformDigits.Weight
open Finset BinomialRow OnePolynomial

section
variable {Γ A x y : ℤ} {h m : ℕ} {S C : ℕ → ℤ}

theorem delta_add (A : ℤ) (h : ℕ) (S : ℕ → ℤ) (n : ℕ) :
    delta A h S n + S n = part A h (mix (-A) S) n := by
  rw [delta, neg_add_eq_sub, sub_eq_iff_eq_add, part]
  let f := fun k => (n.choose k : ℤ) * A^k * mix (-A) S (n-k)
  have full : S n = ∑ k ∈ range (n+1), f k := by
    calc
      _ = mix A (mix (-A) S) n := by rw [mix_mix, add_neg_cancel, mix_id]
      _ = _ := by
        rw [mix, ← sum_range_reflect]
        refine sum_congr rfl fun k hk => ?_
        have le := Nat.le_of_lt_succ (mem_range.mp hk)
        simp only [f, Nat.add_sub_cancel, Nat.sub_sub_self le, Nat.choose_symm le]
  rw [full]
  rcases le_total h (n+1) with hh|hh
  · exact (sum_range_add_sum_Ico f hh).symm
  rw [Ico_eq_empty_of_le hh, sum_empty, add_zero]
  refine sum_subset (range_mono hh) ?_
  intro k _ hk
  simp [f, Nat.choose_eq_zero_of_lt (show n < k by simp only [mem_range] at hk; omega)]

theorem translated (hc : ∀ i, C i = mix (-(Γ*x+A)) S i) :
    mix (-A) S = mix (Γ*x) C := by
  rw [funext hc, mix_mix, show Γ*x + -(Γ*x+A) = -A by ring]

theorem scaled_mix (Γ x : ℤ) (F : ℕ → ℤ) {n r : ℕ} (hn : n ≤ r) :
    Γ^(r-n) * mix (Γ*x) F n = Flat.S x (fun i => Γ^(r-i) * F i) n := by
  rw [mix, Flat.S, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have split : r-i = (r-n)+(n-i) := by have := mem_range.mp hi; omega
  rw [split, pow_add, mul_pow]
  ring

theorem scaled_delta (hc : ∀ i, C i = mix (-(Γ*x+A)) S i)
    (h : ℕ) {n r : ℕ} (hn : n ≤ r) :
    Γ^(r-n) * (delta A h S n + S n) =
      Flat.S x (fun i => Γ^(r-i) * part A h C i) n := by
  rw [delta_add, translated hc, ← mix_part, scaled_mix Γ x _ hn]

theorem late_delta (hm : 0 < m) (hx : x = 0 ∨ x = 1)
    (hc : ∀ i, C i = mix (-(Γ*x+A)) S i) (hy : S 0 = y) :
    core m m Γ x A S C + finalDelta m m Γ A S = Γ^(r m m)*x*y := by
  let c := fun i => Γ^(r m m-i) * part A m C i
  have zero : c 0 = Γ^(r m m) * y := by
    dsimp only [c,part]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hm)]
    · simp [hc,hy]
    · intro k _ hk
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  calc
    _ = OnePolynomial.B m m x c := by
      rw [core,finalDelta,← sum_add_distrib,OnePolynomial.B]
      refine sum_congr rfl fun n hn => ?_
      have le := Nat.le_of_lt_succ (mem_Ico.mp hn).2
      have act : Γ^(r m m-n) * (delta A m S n + S n) = Flat.S x c n :=
        scaled_delta hc m le
      rw [← act,Int.cast_id]
      simp only [c,factor,ite_true,Flat.bStar]
      ring
    _ = _ := (B_self hm x _ c hx zero).trans (by ring)

end

namespace Program
open OneCompute (Input)
variable (v : Params) (w : Input)
local notation "r₀" => r v.m v.h

theorem weighted_row (i : ℕ) (hi : 0 < i) (hr : i ≤ r₀) :
    gamma v^(r₀-i) * mix (-(w.A : ℤ)) (S v w) i =
      den v*w.x*w.y + w.x * (∑ k ∈ Ico 1 i, (i.choose k:ℤ) * gamma v^(r₀-k) *
        C v w k) + gamma v^(r₀-i) * C v w i := by
  have hp (k : ℕ) (hk : 0 < k) : w.x^k = w.x := by
    rcases w.is_bit with e | e <;> simp [e, hk.ne']
  have hc := C_eq v w
  unfold L at hc
  have hy : C v w 0 = w.y := by rw [hc, mix_zero, S_zero]
  rw [translated hc, scaled_mix _ _ _ hr, Flat.S, sum_range_succ,
    sum_range_eq_add_Ico _ hi, hy, Nat.choose_zero_right, Nat.choose_self,
    Nat.sub_zero, Nat.sub_self,hp i hi,pow_zero,den_eq,mul_sum]
  simp only [Nat.cast_one,one_mul,Nat.sub_zero]
  refine congrArg (· + _) (congrArg₂ (· + ·) (by ring) (sum_congr rfl fun k hk => ?_))
  rw [hp _ (Nat.sub_pos_of_lt (mem_Ico.mp hk).2)]
  ring

/-- In the short range the binomial coefficient pays the factor two.
In the long range the low part vanishes. -/
theorem low_end {k : ℕ} (hk : k ∈ Ico 1 r₀) :
    coefficient v r₀ k * q v w k =
      if v.h = 1 then (Nat.choose r₀ k : ℤ) * gamma v^(r₀-k) * C v w k
      else 0 := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp hk
  rw [coefficient, ite_eq_left rfl, q, rowScale]
  by_cases hh : v.h = 1
  · have even : (2:ℤ) ∣ (Nat.choose r₀ k : ℤ) := by
      have hm : r₀ = 2^(v.J*v.t) := by rw [hh, r_one, v.digits, v.binary]
      rw [hm] at lt ⊢
      exact Int.natCast_dvd_natCast.mpr (Nat.prime_two.dvd_choose_pow (Nat.ne_of_gt pos) lt.ne)
    rw [ite_eq_left hh, ite_eq_left hh, ← mul_assoc, ← mul_assoc, Int.ediv_mul_cancel even]
  simp [hh]

theorem gain_delta :
    gain v w + finalDelta v.m v.h (gamma v) w.A (S v w) =
      den v*w.x*w.y + B v w r₀ := by
  rw [B, sum_congr rfl (fun k hk => low_end v w hk),gain_eq]
  by_cases hh : v.h = 1
  · have hm : 1 < v.m := v.q_two.trans v.q_le_m
    have ht : 0 < r₀ := v.m_pos.trans_le v.row_bounds.1
    have e := weighted_row v w r₀ ht le_rfl
    have a := delta_add (w.A : ℤ) 1 (S v w) v.m
    rw [core, finalDelta]
    simp only [hh, K_one, r_one, Nat.Ico_succ_singleton, sum_singleton, b, P_one,
      Polynomial.coeff_X_pow, Nat.sub_self, pow_zero, factor, ite_true, ite_eq_right hm.ne,
      Int.cast_id,part,sum_range_one,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at e a ⊢
    linarith only [a,e]
  simp only [ite_eq_right hh, sum_const_zero, mul_zero, add_zero]
  rw [den_eq,v.endpoints.resolve_left hh]
  exact late_delta v.m_pos w.is_bit (C_eq v w) (S_zero v w)

end Program
end UniformDigits.Weight
