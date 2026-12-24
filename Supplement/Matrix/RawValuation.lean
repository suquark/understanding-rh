-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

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

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score
