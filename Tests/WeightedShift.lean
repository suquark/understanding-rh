import RH.Digits.Correction.WeightTransport
import Mathlib.Algebra.Polynomial.Taylor

/-! Independent coefficient check of the scalar translation.
The coefficient of U^k in F(T+U) is the k-th Hasse derivative of F.
The integer read keeps this coefficient for 0 ≤ k < h. -/
namespace UniformDigits.CheckPaper
open Finset Polynomial BinomialRow
noncomputable section
variable {R : Type*} [CommRing R]

def table (S : ℕ → R) : R[X] →+ R where
  toFun F := F.sum (fun n p => p * S n)
  map_zero' := by simp
  map_add' _ _ := sum_add_index _ _ _ (by simp) (by simp [add_mul])

@[simp] theorem table_monomial (S : ℕ → R) (n : ℕ) (p : R) :
    table S (monomial n p) = p * S n :=
  sum_monomial_index p (fun i q => q * S i) (by simp)

theorem table_mul (S : ℕ → R) (p : R) (F : R[X]) :
    table S (C p * F) = p * table S F := by
  induction F using Polynomial.induction_on' with
  | monomial n q => rw [C_mul_monomial, table_monomial, table_monomial, mul_assoc]
  | add F G f g => rw [mul_add,map_add,f,g,map_add,mul_add]

theorem table_mix (L : R) (S : ℕ → R) (F : R[X]) :
    table (mix L S) F = table S (taylor L F) := by
  induction F using Polynomial.induction_on' with
  | add F G f g => rw [map_add,map_add,map_add,f,g]
  | monomial n q =>
    rw [table_monomial,taylor_monomial,table_mul,add_pow,map_sum,mix]
    refine congrArg (q * ·) (sum_congr rfl fun i _ => ?_)
    rw [show X^i * C L^(n-i) * (n.choose i : R[X]) =
      monomial i ((n.choose i:R) * L^(n-i)) by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_natCast]
        ring,table_monomial]

theorem row_table (L p : R) (S : ℕ → R) (F : R[X]) :
    table (mix L S) (taylor p F) = table S (taylor (L+p) F) := by
  rw [table_mix,taylor_taylor]

def keep (A : R) (h : ℕ) (F : R[X]) : R[X] :=
  ∑ k ∈ range h, C (A^k) * hasseDeriv k F

theorem table_part (A : R) (h : ℕ) (S : ℕ → R) (F : R[X]) :
    table (part A h S) F = table S (keep A h F) := by
  induction F using Polynomial.induction_on' with
  | add F G f g =>
    rw [map_add,f,g,← map_add]
    simp only [keep,map_add,mul_add,sum_add_distrib]
  | monomial n q =>
    rw [table_monomial,part,mul_sum,keep,map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hasseDeriv_monomial, table_mul, table_monomial]
    ring

def correction (A : R) (h : ℕ) (F : R[X]) := taylor (-A) (keep A h F) - F

theorem weighted (g a x : R) (h : ℕ) (S : ℕ → R) (F : R[X]) :
    table (part a h (mix (-(g*x+a)) S)) (taylor (g*x) F) - table S F =
      table S (correction a h F) := by
  rw [← table_mix, mix_part, mix_mix, show g*x + -(g*x+a) = -a by ring,
      table_part, table_mix, correction, map_sub]

/-- The proof uses the polynomial tail itself, independently of the
production proof of delta_add. When h > n the entire monomial is kept. -/
theorem factor_power (a : R) (h n : ℕ) :
    keep a h (X^n) + (∑ k ∈ Ico h (n+1), C ((n.choose k:R) * a^k) * X^(n-k)) =
      taylor a (X^n) := by
  let f := fun k => C ((n.choose k:R) * a^k) * X^(n-k)
  have each : keep a h (X^n) = ∑ k ∈ range h, f k := by
    rw [keep]
    refine sum_congr rfl fun k _ => ?_
    rw [X_pow_eq_monomial,hasseDeriv_monomial,mul_one,C_mul_monomial]
    dsimp only [f]
    rw [C_mul_X_pow_eq_monomial,mul_comm (a^k)]
  rw [each]
  trans ∑ k ∈ range (n+1), f k
  · rcases le_total h (n+1) with hh|hh
    · exact sum_range_add_sum_Ico f hh
    rw [Ico_eq_empty_of_le hh,sum_empty,add_zero]
    refine (sum_subset (range_mono hh) ?_).symm
    intro k _ hk
    simp [f,Nat.choose_eq_zero_of_lt (show n < k by simp only [mem_range] at hk; omega)]
  rw [taylor_X_pow,add_comm X,add_pow]
  refine sum_congr rfl fun k _ => ?_
  simp only [f,map_mul,map_pow,map_natCast]
  ring

theorem delta_power (a : ℤ) (h n : ℕ) (S : ℕ → ℤ) :
    table S (correction a h (X^n)) = Weight.delta a h S n := by
  have full := congrArg (taylor (-a)) (factor_power a h n)
  rw [map_add,taylor_taylor,neg_add_cancel,taylor_zero] at full
  rw [correction,show taylor (-a) (keep a h (X^n)) - X^n =
      - taylor (-a) (∑ k ∈ Ico h (n+1), C ((n.choose k:ℤ) * a^k) * X^(n-k)) by
        conv_lhs => rhs; rw [← full]
        ring,
      map_neg,← table_mix,map_sum,Weight.delta]
  exact congrArg Neg.neg (sum_congr rfl fun k _ => by rw [C_mul_X_pow_eq_monomial,table_monomial])

theorem factor_all (a : ℤ) (h : ℕ) (S : ℕ → ℤ) (F : ℤ[X]) :
    table S (correction a h F) = table (Weight.delta a h S) F := by
  have power (n : ℕ) : part a h (mix (-a) S) n - S n = Weight.delta a h S n := by
    have e := delta_power a h n S
    rw [correction,map_sub,← table_mix,← table_part,X_pow_eq_monomial,
      table_monomial,table_monomial] at e
    simpa only [one_mul] using e
  rw [correction,map_sub,← table_mix,← table_part]
  induction F using Polynomial.induction_on' with
  | add F G f g => rw [map_add,map_add,map_add,← f,← g]; ring
  | monomial n q => rw [table_monomial,table_monomial,table_monomial,← power]; ring

theorem program_weighted (v : Weight.Program.Params) (w : OneCompute.Input) (h : ℕ)
    (F : ℤ[X]) :
    table (part (w.A:ℤ) h (Weight.Program.C v w))
      (taylor (Weight.Program.gamma v*w.x) F) - table (Weight.Program.S v w) F =
      table (Weight.delta w.A h (Weight.Program.S v w)) F := by
  rw [funext (Weight.Program.C_eq v w), Weight.Program.L, weighted, factor_all]

end
end UniformDigits.CheckPaper

namespace UniformDigits.CheckPaper
open Finset Polynomial OnePolynomial BinomialRow
noncomputable section

def F (m h : ℕ) (g : ℤ) : ℤ[X] :=
  ∑ i ∈ Ico (K m h) (r m h + 1),
    C ((r m h).choose i : ℤ) * (X^i * (C g-X)^(r m h-i))

private theorem sub_coeff (g : ℤ) (k n : ℕ) :
    ((C g-X)^k).coeff n = ((1-X : ℤ[X])^k).coeff n * g^(k-n) := by
  rw [show C g - X = -(X + C (-g)) by simp; ring,
    show (1-X : ℤ[X]) = -(X + C (-1)) by simp; ring,
    neg_pow (X + C (-g)), neg_pow (X + C (-1:ℤ)), ← C_1, ← map_neg, ← map_pow, coeff_C_mul, coeff_C_mul,
    coeff_X_add_C_pow, coeff_X_add_C_pow, neg_pow g]
  ring

theorem F_coeff (m h : ℕ) (g : ℤ) (n : ℕ) :
    (F m h g).coeff n = b m h n * g^(r m h-n) := by
  rw [F,b,P,finsetSum_coeff,finsetSum_coeff,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Flat.term,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · rename_i he
    rw [sub_coeff, Nat.sub_sub, Nat.add_sub_of_le he, mul_assoc]
  · simp

theorem F_expansion (m h : ℕ) (g : ℤ) :
    F m h g = ∑ n ∈ Ico (K m h) (r m h+1),
      monomial n (b m h n * g^(r m h-n)) := by
  apply Polynomial.ext
  intro n
  rw [F_coeff,finsetSum_coeff]
  simp only [coeff_monomial,sum_ite_eq',mem_Ico]
  split
  · rfl
  · rename_i out
    have low : b m h n = 0 := by
      rw [b,P,finsetSum_coeff]
      refine sum_eq_zero fun i hi => ?_
      rw [Flat.term_coeff]
      by_cases hn : n ≤ r m h
      · have small : n < i := by have := mem_Ico.mp hi; omega
        simp [Nat.choose_eq_zero_of_lt small]
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]
    rw [low,zero_mul]

theorem terminal (g a : ℤ) (m h : ℕ) (S : ℕ → ℤ) :
    table (Weight.delta a h S) (F m h g) = Weight.finalDelta m h g a S := by
  rw [F_expansion, map_sum, Weight.finalDelta]
  exact sum_congr rfl fun _ _ => table_monomial ..

/-- An ordinary row restores no positive power of A and has its own
scale. The terminal polynomial restores exactly the first h terms. -/
def rowTest (v : Weight.Program.Params) (i : ℕ) : ℤ[X] :=
  if i = r v.m v.h then F v.m v.h (Weight.Program.gamma v)
  else monomial i (Weight.Program.rowScale v i)

def depth (v : Weight.Program.Params) (i : ℕ) : ℕ :=
  if i = r v.m v.h then v.h else 1

theorem program_Y (v : Weight.Program.Params) (w : OneCompute.Input) (i : ℕ) :
    table (Weight.delta w.A (depth v i) (Weight.Program.S v w)) (rowTest v i) =
      Weight.Program.Y v w i := by
  simp only [rowTest,depth,Weight.Program.Y]
  split
  · exact terminal ..
  rw [table_monomial]
  have b := delta_power (w.A:ℤ) 1 i (Weight.Program.S v w)
  rw [correction,map_sub,← table_mix,← table_part,X_pow_eq_monomial,
    table_monomial,table_monomial] at b
  simp only [one_mul,part,sum_range_one,Nat.choose_zero_right,Nat.cast_one,
    pow_zero,Nat.sub_zero,mix_eq,add_sub_cancel_right] at b
  rw [b]

theorem program_difference (v : Weight.Program.Params) (w : OneCompute.Input) (i : ℕ) :
    table (part (w.A:ℤ) (depth v i) (Weight.Program.C v w))
      (taylor (Weight.Program.gamma v*w.x) (rowTest v i)) -
      table (Weight.Program.S v w) (rowTest v i) = Weight.Program.Y v w i :=
  (program_weighted v w _ _).trans (program_Y v w i)

end
end UniformDigits.CheckPaper

#print axioms UniformDigits.CheckPaper.row_table
#print axioms UniformDigits.CheckPaper.table_part
#print axioms UniformDigits.CheckPaper.factor_all
#print axioms UniformDigits.CheckPaper.program_weighted
#print axioms UniformDigits.CheckPaper.delta_power
#print axioms UniformDigits.CheckPaper.terminal
#print axioms UniformDigits.CheckPaper.program_difference

/-! For the two actual parameter choices, select the terms of F(T+U)
with T-degree at least m and U-degree below m before using the bit. -/
namespace UniformDigits.CheckPaper.Selection
noncomputable section
open Finset Polynomial OnePolynomial BinomialRow Weight

variable (v : Program.Params) (w : OneCompute.Input)

local notation "R" => r v.m v.h
local notation "g" => Program.gamma v
local notation "F₀" => F v.m v.h g
local notation "band" => Ico (K v.m v.h) (R+1)

/-- Each pair (n,k) uses the term with exponents (n-k,k) in (T+U)^n. -/
def selected (m n : ℕ) := {k ∈ range (n+1) | m ≤ n-k ∧ k < m}

theorem indices {n : ℕ} (hn : n ∈ band) : selected v.m n = range v.h := by
  obtain ⟨a,b⟩ := mem_Ico.mp hn
  have hm := v.m_pos
  ext k
  simp only [selected,mem_filter,mem_range]
  rcases v.endpoints with h|h
  · rw [h,K_one] at a
    rw [h,r_one] at b
    rw [h]
    omega
  rw [h,K_self v.m_pos] at a
  rw [h]
  omega

theorem powers_kept {n : ℕ} (hn : n ∈ band) (k : ℕ) :
    k ∈ selected v.m n ↔ k ≤ K v.m v.h - v.m := by
  rw [indices v hn,mem_range]
  have := v.multiplicity
  have hp := v.h_pos
  omega

/-- Inner variable T, outer variable U. Translating the outer polynomial
    by T gives F(U+T), with integer coefficients in both variables. -/
def plane : Polynomial (Polynomial ℤ) := taylor (X : ℤ[X]) ((F₀).map C)

theorem plane_coeff (i k : ℕ) :
    ((plane v).coeff k).coeff i = ((i+k).choose k : ℤ) * (F₀).coeff (i+k) := by
  rw [plane,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X,hasseDeriv_coeff]

def phi (A : ℤ) : ℤ[X] :=
  ∑ n ∈ band, ∑ k ∈ selected v.m n,
    monomial (n-k) (A^k * ((plane v).coeff k).coeff (n-k))

theorem phi_terms (A : ℤ) :
    phi v A = ∑ n ∈ band, ∑ k ∈ selected v.m n,
      monomial (n-k) (A^k * ((n.choose k : ℤ) * (F₀).coeff n)) := by
  refine sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_
  rw [plane_coeff,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))]

theorem phi_eq (A : ℤ) : phi v A = keep A v.h F₀ := by
  rw [phi_terms,keep]
  conv_rhs => arg 2; ext k; rw [F_expansion, map_sum, mul_sum]
  rw [sum_comm (s:=range v.h)]
  refine sum_congr rfl fun n hn => ?_
  rw [indices v hn]
  refine sum_congr rfl fun k _ => ?_
  rw [hasseDeriv_monomial,C_mul_monomial,F_coeff]

def shifted : ℤ[X] := taylor (g*w.x) (phi v w.A)

def c (i : ℕ) := (shifted v w).coeff i

theorem c_monomials (i : ℕ) :
    c v w i = ∑ n ∈ band, ∑ k ∈ selected v.m n,
      ((F₀).coeff n * (n.choose k : ℤ) * (w.A : ℤ)^k *
        ((n-k).choose i : ℤ) * (g*w.x)^(n-k-i)) := by
  simp only [c,shifted,phi_terms,map_sum,finsetSum_coeff,taylor_monomial,coeff_C_mul,
    coeff_X_add_C_pow]
  exact sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring

theorem leading : c v w R = (F₀).coeff R := by
  have pos := v.m_pos
  have kr : K v.m v.h ≤ R := by
    rcases v.endpoints with h|h
    · simp [h]
    rw [h,K_self pos,r_self pos]
    omega
  rw [c_monomials, sum_eq_single_of_mem R (mem_Ico.mpr ⟨kr,lt_add_one _⟩)]
  · rw [indices v (mem_Ico.mpr ⟨kr,lt_add_one _⟩),
      sum_eq_single_of_mem 0 (mem_range.mpr v.h_pos)]
    · simp
    · intro k _ hk
      simp [Nat.choose_eq_zero_of_lt (show R-k < R by have := v.row_bounds.1; omega)]
  · intro n hn h
    exact sum_eq_zero fun k _ => by
      simp [Nat.choose_eq_zero_of_lt (show n-k < R by have := mem_Ico.mp hn; omega)]

private theorem read_all (D : ℕ → ℤ) :
    table D (shifted v w) = ∑ i ∈ range (R+1), c v w i * D i := by
  change (shifted v w).sum (fun i a => a * D i) = _
  apply Polynomial.sum_eq_of_subset _ (fun i => zero_mul _)
  intro i hi
  by_contra bad
  have hi' : c v w i = 0 := by
    rw [c_monomials]
    exact sum_eq_zero fun n hn => sum_eq_zero fun k _ => by
      simp [Nat.choose_eq_zero_of_lt (show n-k < i by
        have := mem_Ico.mp hn; simp only [mem_range] at bad; omega)]
  exact mem_support_iff.mp hi hi'

/-- Transfer the bit shift to the row sequence before restricting the U powers. -/
theorem acted (D : ℕ → ℤ) :
    ∑ i ∈ range (R+1), c v w i * D i =
      ∑ n ∈ band, b v.m v.h n * Flat.S w.x
        (fun i => g^(R-i) * part (w.A : ℤ) v.h D i) n := by
  rw [← read_all, shifted, phi_eq, ← table_mix, ← table_part, ← mix_part,
    F_expansion, map_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [table_monomial,mul_assoc,scaled_mix _ _ _ (Nat.le_of_lt_succ (mem_Ico.mp hn).2)]

theorem row_weight :
    ∑ i ∈ range (R+1), c v w i * Program.C v w i =
      table (Program.S v w) F₀ + Program.Y v w R := by
  rw [← read_all, shifted,phi_eq,← table_mix,← table_part,← mix_part,table_mix,
    ← program_Y v w R, rowTest, depth, ite_eq_left rfl,ite_eq_left rfl,
    ← program_weighted]
  ring

theorem omitted :
    table (Program.S v w) (taylor (-(w.A:ℤ)) (phi v w.A) - F₀) =
      finalDelta v.m v.h g w.A (Program.S v w) := by
  rw [phi_eq]
  exact (factor_all ..).trans (terminal ..)

private theorem part_zero (D : ℕ → ℤ) :
    part (w.A : ℤ) v.h D 0 = D 0 := by
  rw [part, sum_eq_single_of_mem 0 (mem_range.mpr v.h_pos)]
  · simp
  · intro k _ hk
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]

/-- In the longer range the flat-polynomial identity applies to an
    arbitrary sequence, including a probe at just one row. -/
theorem long (h : v.h = v.m) (D : ℕ → ℤ) :
    (∑ i ∈ range (R+1), c v w i * D i) +
      (∑ n ∈ band, b v.m v.h n * g^(R-n) *
        (factor v.m v.h w.x n * part (w.A:ℤ) v.h D n)) =
      w.x * (g^R * D 0) := by
  let T := fun i => g^(R-i) * part (w.A:ℤ) v.h D i
  have use : OnePolynomial.B v.m v.h w.x T = w.x * (g^R * D 0) := by
    have hT : T 0 = g^R * D 0 := by
      simp only [T,Nat.sub_zero,part_zero v w D]
    rw [h] at hT ⊢
    exact B_self v.m_pos w.x _ T w.is_bit hT
  rw [acted, ← use, OnePolynomial.B, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  change b v.m v.h n * Flat.S w.x T n + _ =
    b v.m v.h n * (Flat.S w.x T n + Flat.bStar w.x n * T n)
  rw [mul_add, factor,ite_eq_left h]
  congr 1
  unfold T Flat.bStar
  ring

theorem long_low (h : v.h = v.m) {i : ℕ} (hi : i < v.m) :
    c v w i = if i = 0 then g^R * w.x else 0 := by
  let T := fun k : ℕ => if i = k then (1:ℤ) else 0
  have hT (n : ℕ) (hn : n ∈ band) : part (w.A:ℤ) v.h T n = 0 := by
    rw [part, ← indices v hn]
    refine sum_eq_zero fun k hk => ?_
    have le : v.m ≤ n-k := (mem_filter.mp hk).2.1
    simp [T, show i ≠ n-k by omega]
  have e := long v w h T
  have off : (∑ n ∈ band, b v.m v.h n * g^(R-n) *
        (factor v.m v.h w.x n * part (w.A:ℤ) v.h T n)) = 0 :=
    sum_eq_zero fun n hn => by rw [hT n hn,mul_zero,mul_zero]
  rw [off,add_zero, sum_eq_single_of_mem i
      (mem_range.mpr (Nat.lt_succ_of_le (hi.le.trans v.row_bounds.1)))] at e
  · simpa [T,mul_ite,mul_comm] using e
  · intro k _ hk
    simp [T,hk.symm]

theorem short_coeff (h : v.h = 1) (i : ℕ) :
    c v w i = (v.m.choose i : ℤ) * (g*w.x)^(v.m-i) := by
  rw [c_monomials]
  simp only [h,K_one,r_one,Nat.Ico_succ_singleton,sum_singleton]
  have hs : selected v.m v.m = range 1 := by
    simpa only [h,K_one,r_one] using indices v (n:=v.m) (by simp [h])
  rw [hs,sum_range_one]
  simp [F]

theorem constant : c v w 0 = Program.den v * w.x := by
  rw [Program.den_eq]
  rcases v.endpoints with h|h
  · rw [short_coeff v w h,h,r_one,mul_pow]
    rcases w.is_bit with e|e <;> simp [e,v.m_pos.ne']
  rw [long_low v w h v.m_pos,ite_eq_left rfl]

theorem low (i : ℕ) (hi : i ∈ Ico 1 v.m) :
    c v w i = 2 * w.x * g^(R-i) * Program.coefficient v R i := by
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  rw [Program.coefficient,ite_eq_left rfl]
  by_cases h : v.h = 1
  · rw [ite_eq_left h,short_coeff v w h,h,r_one,mul_pow]
    have even : (2:ℤ) ∣ (v.m.choose i : ℤ) := by
      have hm : v.m = 2^(v.J*v.t) := by rw [v.digits,v.binary]
      rw [hm] at up ⊢
      exact Int.natCast_dvd_natCast.mpr (Nat.prime_two.dvd_choose_pow (Nat.ne_of_gt lo) up.ne)
    have hx : w.x^(v.m-i) = w.x := by
      rcases w.is_bit with e|e <;> simp [e,Nat.sub_ne_zero_of_lt up]
    rw [hx, mul_comm _ (_ / 2),← mul_assoc,← mul_assoc,← mul_assoc,Int.ediv_mul_cancel even]
    ring
  rw [long_low v w (v.endpoints.resolve_left h) up,
    ite_eq_right (show i ≠ 0 by omega),ite_eq_right h,mul_zero]

/-- The exact form with the two cases expressed by K. -/
theorem row_bit (i : ℕ) (hi : i ∈ Ico 1 v.m) :
    c v w i = 2 * w.x * g^(R-i) *
      (if K v.m v.h = v.m then (v.m.choose i : ℤ) / 2 else 0) := by
  rw [low v w i hi,Program.coefficient,ite_eq_left rfl]
  by_cases h : v.h = 1
  · simp [h]
  have hk : K v.m v.h ≠ v.m := by have := v.multiplicity; omega
  simp [h,hk]

/-- The high part of the translated polynomial is exactly the signed
    correction used in the program, for every choice of row values D. -/
theorem high (D : ℕ → ℤ) :
    (∑ i ∈ Ico v.m (R+1), c v w i * D i) =
      -(∑ n ∈ band, b v.m v.h n * g^(R-n) *
        (factor v.m v.h w.x n * part (w.A:ℤ) v.h D n)) := by
  by_cases h : v.h = 1
  · have ne : 1 ≠ v.m := (show 1 < v.m from v.q_two.trans v.q_le_m).ne
    have hc := short_coeff v w h v.m
    simp [h,ne,hc,b,factor,part]
  let T := fun i => if v.m ≤ i then D i else 0
  have hv (n : ℕ) (hn : n ∈ band) :
      part (w.A:ℤ) v.h T n = part (w.A:ℤ) v.h D n := by
    rw [part,part,← indices v hn]
    exact sum_congr rfl fun k hk => by rw [show T (n-k) = D (n-k) from
      ite_eq_left (mem_filter.mp hk).2.1]
  have e := long v w (v.endpoints.resolve_left h) T
  rw [show T 0 = 0 from ite_eq_right v.m_pos.not_ge,mul_zero,mul_zero,
      ← sum_range_add_sum_Ico _ (Nat.le_succ_of_le v.row_bounds.1),
      sum_eq_zero (s:=range v.m) (f:=fun i => c v w i * T i)
        (fun i hi => by simp [T,(mem_range.mp hi).not_ge]),zero_add] at e
  rw [← eq_neg_iff_add_eq_zero] at e
  have agree (i : ℕ) (hi : i ∈ Ico v.m (R+1)) : T i = D i :=
    ite_eq_left (mem_Ico.mp hi).1
  rw [sum_congr rfl (fun i hi => by rw [agree i hi]),sum_congr (rfl : (band) = band)
    (fun n hn => by rw [hv n hn])] at e
  exact e

/-- Group all the old terms with n-k=i. The only variable local
    multiplier needed for a grouped term is factor(x,n) times A^k. -/
theorem grouped (i : ℕ) (hi : i ∈ Ico v.m (R+1)) :
    c v w i = -(∑ n ∈ band, ∑ k ∈ range v.h, if n-k = i then
       (F₀).coeff n * (n.choose k : ℤ) * (factor v.m v.h w.x n * (w.A:ℤ)^k)
      else 0) := by
  have h := high v w (fun j => if j = i then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hi] at h
  rw [h]
  refine congrArg Neg.neg (sum_congr rfl fun n _ => ?_)
  rw [part,mul_sum,mul_sum,F_coeff]
  refine sum_congr rfl fun k _ => ?_
  split <;> ring

theorem local_data (w' : OneCompute.Input) (hx : w.x = w'.x) (ha : w.A = w'.A) :
    c v w = c v w' := by
  funext i
  rw [c,c,shifted,shifted,hx,ha]

def G (S D : ℕ → ℤ) : ℤ := table S F₀ - ∑ i ∈ Ico v.m (R+1), c v w i * D i

/-- The equality is coefficientwise in the rows. Their recurrence and
    bounds are unnecessary until the actual program is substituted. -/
theorem core_eq (S D : ℕ → ℤ) :
    G v w S D = core v.m v.h g w.x w.A S D := by
  rw [G,high,sub_neg_eq_add,F_expansion,map_sum,← sum_add_distrib,core]
  exact sum_congr rfl fun n _ => by rw [table_monomial,Int.cast_id,mul_add]

theorem gain :
    G v w (Program.S v w) (Program.C v w) = Program.gain v w :=
  (core_eq v w _ _).trans (Program.gain_eq v w).symm

theorem run (t : OneCompute.Fan) :
    let value := G v w (Program.S v w) (Program.C v w) - Program.den v * w.x * w.y
    Program.input v w R = value ∧
    (Program.run v w t).allCoeffs = [w.x*w.y,value] ∧
    Program.run v w t =
      Program.finish v.j (Program.expo v) (w.x*w.y) value (Program.f t) (Program.e v w t) := by
  rw [gain]
  exact ⟨by simp [Program.input],rfl,rfl⟩

/-- The weights used in the original recovery rule agree with the low
    coefficients, including the factor two in the row scale. -/
theorem low_rows :
    (∑ i ∈ Ico 1 v.m, c v w i * Program.C v w i) = Program.B v w R := by
  have upto : (∑ i ∈ Ico 1 v.m, Program.coefficient v R i * Program.q v w i) =
      ∑ i ∈ Ico 1 R, Program.coefficient v R i * Program.q v w i := by
    refine sum_subset (Ico_subset_Ico le_rfl v.row_bounds.1) (fun i hi h => ?_)
    by_cases e : v.h = 1
    · exact (h (by simpa [e] using hi)).elim
    · simp [Program.coefficient,e]
  rw [Program.B,← upto, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [low v w i hi,Program.q,Program.rowScale]
  ring

/-- Split the full read at m to recover the terminal identity without
    assuming the program's terminal formula. -/
theorem recover :
    Program.gain v w + finalDelta v.m v.h g w.A (Program.S v w) =
      Program.den v * w.x * w.y + Program.B v w R := by
  have base : Program.C v w 0 = w.y := by
    rw [Program.C_eq,mix_zero,Program.S_zero]
  have total := row_weight v w
  rw [← sum_range_add_sum_Ico _ (Nat.le_succ_of_le v.row_bounds.1),
    sum_range_eq_add_Ico _ v.m_pos, constant,base,low_rows,
    Program.Y,ite_eq_left rfl] at total
  rw [← gain,G]
  change (_ + _ + ∑ i ∈ Ico v.m (R+1), c v w i * Program.C v w i) = _ at total
  rw [sub_add_eq_add_sub,← total]
  ring

#print axioms indices
#print axioms powers_kept
#print axioms plane_coeff
#print axioms phi_terms
#print axioms phi_eq
#print axioms c_monomials
#print axioms leading
#print axioms acted
#print axioms row_weight
#print axioms omitted
#print axioms long
#print axioms long_low
#print axioms short_coeff
#print axioms constant
#print axioms low
#print axioms row_bit
#print axioms high
#print axioms grouped
#print axioms local_data
#print axioms core_eq
#print axioms gain
#print axioms run
#print axioms low_rows
#print axioms recover

end
end UniformDigits.CheckPaper.Selection
