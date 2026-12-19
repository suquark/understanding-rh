module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Legendre estimates for local comparison

We state the bounds on **logarithmic charges** used in mask exchange. Uniformity
about which place lies over the prime is important here: the hot price (including
the absolute value) may vary with `t`, with our control coming entirely from its value
on the rational integer `p`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score

variable {p : ℕ}

section
variable {K : Type*} [Field K]

/-! ## Restriction of a hot absolute value -/

lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one (by simp) (map_one v)) ?_
  by_contra! hvn
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  apply lt_irrefl (1 : ℝ)
  calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ < 1 := by
      simp only [map_mul, max_lt_iff]
      have hbnd (z : ℤ) : v z ≤ 1 :=
        hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg
      exact ⟨(mul_le_of_le_one_left (v.nonneg _) (hbnd a)).trans_lt hv',
        (mul_le_of_le_one_left (v.nonneg _) (hbnd b)).trans_lt hvn⟩

variable [hp : Fact p.Prime]

lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ padicValNat p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out]

end

variable [hp : Fact p.Prime]

/-! ## Legendre defect -/

/-- The digit sum divided by `p-1`, in charge units. -/
def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial

lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  by_cases hj : j = 0
  · simp [hj, defect]
  unfold defect
  rw [sub_nonneg, le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.out.one_lt) :
    0 < (p : ℝ) - 1)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le]
  exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj).le

lemma defect_div (j : ℕ) :
    defect p j = defect p (j / p) + ((j % p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  unfold defect
  rw [← padicValNat_mul_div_factorial (p := p) j, padicValNat_factorial_mul,
    Nat.cast_add]
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hj : (j : ℝ) = p * ((j / p : ℕ) : ℝ) + ((j % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j p).symm
  field_simp [(sub_pos.mpr h).ne']
  linarith

/-- An exact upper bound, with equality when all available digits are full. -/
lemma defect_log (j : ℕ) : defect p j * Real.log p ≤ Real.log (j+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
  by_cases hj : j = 0
  · simp [hj,defect]
  have h := ih (j / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hj) hp.out.one_lt)
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  let r : ℝ := (j % p : ℕ)
  have hr : r ≤ (p:ℝ)-1 := by unfold r; rw [le_sub_iff_add_le]; exact_mod_cast Nat.mod_lt j hp.out.pos
  let a := r/(p-1)
  have ht : a ≤ 1 := (div_le_one (sub_pos.mpr h₁)).mpr hr
  have hn : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (zero_lt_one.trans h₁)) (Set.mem_Ioi.mpr zero_lt_one)
    hn (sub_nonneg.mpr ht) (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,
    show a*p+(1-a)*1=a*(p-1)+1 by ring,
    show a*(p-1)=r from div_mul_cancel₀ _ (sub_pos.mpr h₁).ne'] at hlog
  rw [defect_div,add_mul]
  refine (add_le_add h hlog).trans ?_
  rw [← Real.log_mul (by positivity) (by unfold r; positivity)]
  refine Real.log_le_log (by unfold r; positivity) ?_
  have hy : (j:ℝ) = p * ((j/p:ℕ):ℝ)+r := by unfold r; exact_mod_cast (Nat.div_add_mod j p).symm
  nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (j/p))]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score
