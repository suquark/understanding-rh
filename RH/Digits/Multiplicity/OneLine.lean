import RH.Digits.Multiplicity.OneFan
import RH.Digits.Parameters.OneParameters

/-!
Degree two at all positions. The assignment set I, lane set Λ, base q,
multiplicity m, ring map φ and finite deduction rules d are shared
by every position. Each lane is an integer function on I. In particular,
permuting lanes can depend on the assignment, so the permutation is expanded
into its actual matrix entries before applying the coarse product rule.
-/

namespace UniformDigits.OneLine

open Finset OneFan
open TagStep (Rules)
noncomputable section

variable {I Λ Ω R : Type*} [CommRing R] {m : ℕ} {q : ℤ}

/-- A position contributes its precision B and the row count r.
The construction of a row does not enter the geometric estimates. -/
structure Scale (m : ℕ) (q : ℤ) where
  B : ℝ
  r : ℕ
  large : 16 ≤ B
  degree : 2 ≤ (q : ℝ)
  scale : (q : ℝ) ≤ B
  digits : 0 < m
  count : m ≤ r ∧ r < 4*m

namespace Scale
variable (s : Scale m q)

def D : OneBox.Layout where
  B := s.B
  q := q
  m := m
  r := s.r
  large := s.large
  degree := s.degree
  scale := s.scale
  digits := s.digits
  length := s.count.1
  cap := s.count.2

def permSupport (p : Point) : ℝ := s.B ^ 6000 * max (3 * |p.1|) (-4 * p.2)

theorem shift {p : Point} (hs : s.permSupport p ≤ 7/8) : |p.1| ≤ 1 / s.B ^ 5996 := by
  have h0 := s.D.layout.B_pos
  change 0 < s.B at h0
  rw [le_div_iff₀ (by positivity),mul_comm]
  have h : 1 ≤ s.B := s.D.layout.B_one
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide : 5996 ≤ 6000))
    (abs_nonneg p.1)
  have h' : |p.1| ≤ max (3 * |p.1|) (-4 * p.2) :=
    le_trans (by linarith only [abs_nonneg p.1]) (le_max_left _ _)
  exact hh.trans ((mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ s.B ^ 6000)).trans
    (hs.trans (by norm_num)))

theorem shift_small : 1 / s.B ^ 5996 < s.D.layout.χ / 4 := by
  have h : 1 ≤ s.B := s.D.layout.B_one
  have h0 : 0 < s.B := s.D.layout.B_pos
  change 1 / s.B ^ 5996 < 1 / s.B ^ 12 / 4
  rw [div_div]
  refine one_div_lt_one_div_of_lt (by positivity) (lt_of_lt_of_le ?_
    (pow_le_pow_right₀ h (by decide : 13 ≤ 5996)))
  rw [show 13 = 12 + 1 by decide, pow_succ]
  exact mul_lt_mul_of_pos_left (by linarith only [s.large]) (by positivity)

/-- Use exactly the row count of the polynomial at this position. -/
def ofInput (u : OneParameters.Input) : Scale u.m (u.q : ℤ) where
  B := u.B
  r := OnePolynomial.r u.m u.h
  large := u.layout.large
  degree := by rw [Int.cast_natCast]; exact u.layout.degree
  scale := by rw [Int.cast_natCast]; exact u.layout.scale
  digits := u.m_pos
  count := ⟨u.row_bounds.1,u.row_bounds.2.1⟩

private theorem layout_fields (a b : OneBox.Layout) (hB : a.B = b.B)
    (hq : a.q = b.q) (hm : a.m = b.m) (hr : a.r = b.r) : a = b := by
  cases a
  cases b
  dsimp only at hB hq hm hr
  cases hB
  cases hq
  cases hm
  cases hr
  rfl

theorem layout_eq (u : OneParameters.Input) : (ofInput u).D = u.layout :=
  layout_fields _ _ rfl (Int.cast_natCast u.q) rfl rfl

end Scale

variable {s : Scale m q} {φ : (I → ℤ) →+* R} {d : Rules R Point Ω m}

variable [Fintype Λ] [DecidableEq Λ]

/-- The entry of the permutation matrix in row k and column b. -/
def entry (π : I → Equiv.Perm Λ) (k b : Λ) : I → ℤ :=
  fun i => if π i b = k then 1 else 0

def permute (π : I → Equiv.Perm Λ) (v : Λ → I → ℤ) (k : Λ) : I → ℤ :=
  fun i => v ((π i).symm k) i

theorem matrix (π : I → Equiv.Perm Λ) (v : Λ → I → ℤ) (k : Λ) :
    permute π v k = ∑ b, entry π k b * v b := by
  funext i
  rw [sum_apply, Finset.sum_eq_single ((π i).symm k)]
  · simp [permute, entry]
  · intro b _ hn
    have ne : π i b ≠ k := fun h => hn ((π i).eq_symm_apply.mpr h)
    simp [entry, ne]
  · simp

variable {δ : ℝ}
def offLine (δ : ℝ) (_ : Ω) (p : Point) : Prop := ¬ |p.1-1| ≤ δ

theorem permute_line {π : I → Equiv.Perm Λ} {v : Λ → I → ℤ} {k : Λ}
    (hd : δ ≤ s.D.layout.χ / 4)
    (held : ∀ b, d.F (φ (entry π k b)) 0 (fun _ p => s.permSupport p ≤ 7/8))
    (strip : ∀ b, d.F (φ (v b)) m (fun _ p => ¬ Strip s.D p)) :
    d.F (φ (permute π v k)) m (offLine δ) := by
  rw [matrix, _root_.map_sum]
  refine OneFan.sum_mem le_rfl ?_
  intro b _
  rw [_root_.map_mul]
  refine d.coarse_left (held b) (strip b) ?_
  intro t u p hu hp he
  rw [Prod.fst_add] at he
  apply hp
  unfold Strip
  rw [abs_le] at he ⊢
  have base := abs_le.mp ((s.shift hu).trans s.shift_small.le)
  have hχ := one_div_pos.mpr (pow_pos s.D.layout.B_pos 12)
  change 0 < s.D.layout.χ at hχ
  constructor <;> linarith only [base,he,hd,hχ]

/-- Multiply the integer observed at this site by the same integer in
every assignment. -/
def scale (k : ℤ) (x : I → ℤ) : I → ℤ := fun i => k * x i

variable {x y : I → ℤ} {D : Ω → Point → Prop}

theorem scale_tag (k : ℤ) (hx : d.F (φ x) m D) :
    d.F (φ (scale k x)) m D := by
  have h : scale k x = (k : I → ℤ) * x := by funext i; simp [scale]
  rw [h, _root_.map_mul, map_intCast]
  exact Rules.int_mul le_rfl hx k

theorem sub_tag (hx : d.F (φ x) m D) (hy : d.F (φ y) m D) :
    d.F (φ (x-y)) m D := by
  rw [_root_.map_sub, sub_eq_add_neg]
  exact d.add hx (d.neg hy)

end
end UniformDigits.OneLine
