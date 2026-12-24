import RH.Digits.Arithmetic.OnePolynomial
import RH.Digits.Multiplicity.OneBox
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

/-!
There are just two truncations. Below half the word the final
height estimate has room for the untruncated coefficients. Above
it, the full flat polynomial fits in the powers of two available.
-/

namespace UniformDigits.OneParameters

open OnePolynomial

def choose (q J t j : ℕ) : ℕ :=
  let b := q ^ t
  let m := b ^ J
  if 2*j < m*b^2 then 1 else m

/-- The base is 2. The index t can be any integer at least
max(200,16⌈log₂ J⌉). P is the fixed precision parameter P₀. -/
structure Input where
  q : ℕ
  J : ℕ
  t : ℕ
  P : ℕ
  j : ℕ
  binary : q = 2
  large : 100000 ≤ J
  depth : 200 ≤ t
  room : J ≤ 2 ^ (t / 16)
  precision : 64 ≤ P
  fixed : P ≤ 2 ^ 128
  start : (q ^ t) ^ J ≤ j
  stop : j < (q ^ t) ^ J * (q ^ t) ^ 2

namespace Input

variable (d : Input)

def b := d.q ^ d.t
def m := d.b ^ d.J
def N := d.m * d.b ^ 2
def a := 1024 * d.P
/-- The exponent ends in the input variables. This keeps the natural
number symbolic when elaborating a finite index for an arbitrary task. -/
def Qrow := d.q ^ (2000000 * (d.J*d.t))
def u := d.N - d.j + d.P + 1
def B := d.u ^ 40
def h := choose d.q d.J d.t d.j
/-- The multiplier is 2 in the short row and Qrow^256 in the long row. -/
def ν := min d.h (512000000 * (d.J * d.t))
def e := min d.h (2 * (d.J * d.t))
def Γ := d.q ^ d.ν
def Q := d.q ^ d.e

theorem q_two : 2 ≤ d.q := d.binary.ge
theorem q_pos : 0 < d.q := lt_of_lt_of_le (by decide) d.q_two
theorem J_pos : 0 < d.J := lt_of_lt_of_le (by decide) d.large
theorem t_pos : 0 < d.t := lt_of_lt_of_le (by decide) d.depth
theorem b_pos : 0 < d.b := pow_pos d.q_pos _
theorem m_pos : 0 < d.m := pow_pos d.b_pos _
theorem q_le_b : d.q ≤ d.b := le_self_pow₀ d.q_pos d.t_pos.ne'
theorem b_le_m : d.b ≤ d.m := le_self_pow₀ d.b_pos d.J_pos.ne'
theorem q_le_m : d.q ≤ d.m := d.q_le_b.trans d.b_le_m
theorem digits : d.m = d.q ^ (d.J * d.t) := by rw [m, b, ← pow_mul, Nat.mul_comm]

theorem pow_row {k : ℕ} (hk : k ≤ 2000000) : d.m^k ≤ d.Qrow := by
  rw [Qrow, d.digits, ← pow_mul, Nat.mul_comm (d.J*d.t)]
  exact Nat.pow_le_pow_right d.q_pos (Nat.mul_le_mul_right _ hk)

private theorem two_t {t : ℕ} (ht : 200 ≤ t) : 2 * t ≤ 2 ^ (t / 16) := by
  have h (n : ℕ) (hn : 12 ≤ n) : 32 * (n + 1) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n h₀ ih => rw [pow_succ]; omega
  exact (show 2 * t ≤ 32 * (t / 16 + 1) by omega).trans (h _ (by omega))

/-- The single linear allowance covers the multiplier, the auxiliary
sum and the final denominator. -/
theorem bit_budget : 2^35 * (d.J*d.t) < d.b := by
  have h : d.J * d.t ≤ (2 : ℕ) ^ (d.t / 16 + d.t / 16) := by
    rw [pow_add]
    exact Nat.mul_le_mul d.room (le_trans (by omega : d.t ≤ 2*d.t) (two_t d.depth))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^35) h)
  rw [← pow_add, b, d.binary]
  exact Nat.pow_lt_pow_right (by decide) (by have := d.depth; omega)

theorem ν_late (hh : d.h = d.m) : d.ν = 512000000 * (d.J * d.t) := by
  rw [ν, hh]
  exact min_eq_right (by have := d.bit_budget.trans_le d.b_le_m; omega)

private theorem fixed_budget {L q P n : ℕ} (hq : 2 ≤ q) (hp : P ≤ 2 ^ L) (he : 12 + L ≤ n) :
    4096 * P ≤ q ^ n := by
  calc
    _ ≤ 2 ^ 12 * 2 ^ L := Nat.mul_le_mul_left _ hp
    _ = 2 ^ (12 + L) := (pow_add 2 12 L).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) he
    _ ≤ _ := Nat.pow_le_pow_left hq _

/-- P₀ is fixed while the number of digits grows. Keep the large power
symbolic throughout this argument. -/
theorem precision_room : 4096 * d.P ≤ d.m := by
  rw [d.digits]
  exact fixed_budget d.q_two d.fixed
    (le_trans (by decide : 12 + 128 ≤ 100000 * 200) (Nat.mul_le_mul d.large d.depth))

theorem spare : d.a ≤ d.m :=
  (Nat.mul_le_mul_right d.P (by decide : 1024 ≤ 4096)).trans d.precision_room

theorem budget : 2 * (d.m + d.a) < d.N := by
  have hb : 8 ≤ d.b := by
    rw [b, d.binary]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by have := d.depth; omega : 3 ≤ d.t)
  have h := Nat.pow_le_pow_left hb 2
  have hN : d.m * 64 ≤ d.N := Nat.mul_le_mul_left d.m h
  have ha := d.spare
  have hm := d.m_pos
  omega

theorem h_eq : d.h = if 2*d.j < d.N then 1 else d.m := rfl

theorem endpoints : d.h = 1 ∨ d.h = d.m := by
  rw [d.h_eq]
  split <;> simp

theorem h_dvd : d.h ∣ d.m := by
  rcases d.endpoints with hh | hh
  · rw [hh]; exact one_dvd _
  · rw [hh]

theorem h_pos : 0 < d.h := Nat.pos_of_dvd_of_pos d.h_dvd d.m_pos
theorem h_le_m : d.h ≤ d.m := Nat.le_of_dvd d.m_pos d.h_dvd

theorem multiplicity : K d.m d.h + 1 = d.m + d.h := by
  rcases d.endpoints with hh | hh
  · rw [hh, K_one]
  · rw [hh, K_self d.m_pos]
    have := d.m_pos
    omega

theorem row_bounds :
    d.m ≤ r d.m d.h ∧ r d.m d.h < 4 * d.m ∧ d.m + d.h ≤ K d.m d.h + 1 := by
  rw [d.multiplicity]
  have := d.m_pos
  rcases d.endpoints with hh | hh
  · rw [hh, r_one]; omega
  · rw [hh, r_self d.m_pos]; omega

theorem Q_dvd : d.Q ∣ d.Γ := by
  apply pow_dvd_pow d.q
  exact min_le_min_left _ (Nat.mul_le_mul_right _ (by decide))

theorem early (hh : d.h < d.m) : 2 * d.j < d.N := by
  by_contra! h
  rw [d.h_eq, ite_eq_right (not_lt.mpr h)] at hh
  exact (lt_irrefl _) hh

theorem early_precision (hh : d.h < d.m) : d.m ^ 40 ≤ d.B := by
  have hj := d.early hh
  have hw := d.budget
  apply Nat.pow_le_pow_left
  unfold u
  omega

theorem precision_min : 16 ≤ d.B := by
  have h : 16 ≤ d.u := by unfold u; have := d.precision; omega
  exact h.trans (le_self_pow₀ (by omega) (by decide))

theorem precision_lower : d.q ≤ d.B := by
  rw [d.binary]
  exact le_trans (by decide) d.precision_min

theorem length_le : d.u ≤ d.N ∧ d.N ≤ d.m ^ 2 := by
  have hm : d.b ^ 2 ≤ d.m := Nat.pow_le_pow_right d.b_pos (by have := d.large; omega)
  have hN : d.N ≤ d.m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left d.m hm
  have hu : d.u ≤ d.N := by
    have hp := d.precision_room
    have hj : d.m ≤ d.j := d.start
    have hs : d.j < d.N := d.stop
    have hv := d.precision
    unfold u
    omega
  exact ⟨hu,hN⟩

theorem precision_upper : d.B ≤ d.m ^ 100 := by
  calc
    _ ≤ (d.m ^ 2) ^ 40 := Nat.pow_le_pow_left (d.length_le.1.trans d.length_le.2) 40
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right d.m_pos (by decide)

/-- The layout uses the very same r as the polynomial. -/
noncomputable def layout : OneBox.Layout where
  B := d.B
  q := d.q
  m := d.m
  r := r d.m d.h
  large := by exact_mod_cast d.precision_min
  degree := by exact_mod_cast d.q_two
  scale := by exact_mod_cast d.precision_lower
  digits := d.m_pos
  length := d.row_bounds.1
  cap := d.row_bounds.2.1

theorem band_choice :
    (d.e = 1 ∧ d.layout.r = d.layout.m ∧ (d.layout.m : ℝ) ^ 40 ≤ d.layout.B) ∨
      d.e = 2 * (d.J * d.t) := by
  have hn := Nat.mul_pos d.J_pos d.t_pos
  rcases d.endpoints with hh | hh
  · have hlt : d.h < d.m := by have := d.q_two.trans d.q_le_m; omega
    refine .inl ⟨by unfold e; omega, show r d.m d.h = d.m by rw [hh, r_one], ?_⟩
    change (d.m : ℝ) ^ 40 ≤ (d.B : ℝ)
    exact_mod_cast d.early_precision hlt
  · right
    exact min_eq_right (by have := d.bit_budget.trans_le d.b_le_m; omega)

end Input

/-- A sufficient threshold computable from J. It can be increased to
incorporate any additional lower bound A on the scale. -/
def threshold (J : ℕ) : ℕ := max 200 (16 * Nat.clog 2 J)

private theorem precision_const {L : ℕ} (h : 6 ≤ L) : 64 ≤ 2 ^ L :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- The fixed constants in the paper. No search for an asymptotic
threshold, extra row count or digit budget is required. -/
def paper (J t j : ℕ) (hJ : 100000 ≤ J) (ht : threshold J ≤ t)
    (ha : ((2 : ℕ) ^ t) ^ J ≤ j)
    (hz : j < ((2 : ℕ) ^ t) ^ J * (2 ^ t) ^ 2) : Input where
  q := 2
  J := J
  t := t
  P := 2 ^ 128
  j := j
  binary := rfl
  large := hJ
  depth := (max_le_iff.mp ht).1
  room := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by
    have h := (max_le_iff.mp ht).2
    omega)
  precision := precision_const (by decide)
  fixed := le_rfl
  start := ha
  stop := hz

end UniformDigits.OneParameters
