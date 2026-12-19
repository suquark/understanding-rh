module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section
open PowerSeries
namespace FiniteExponential
variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ : Type*}
noncomputable section

omit [Algebra ℚ R] in
/-- Sum the finite diagonals. The summand is zero outside the triangle. -/
lemma diagonals (N : ℕ) (φ : ℕ × ℕ → R)
    (vanish : ∀ i j, N ≤ i+j → φ (i,j) = 0) :
    ∑ n ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal n, φ p =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, φ (i,j) := by
  let box := Finset.range N ×ˢ Finset.range N
  have e (n) (hn : n ∈ Finset.range N) :
      Finset.antidiagonal n = box.filter fun x => x.1+x.2=n := by
    ext ⟨i,j⟩
    simp only [box,Finset.mem_antidiagonal,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    rw [Finset.mem_range] at hn
    omega
  calc
    _ = ∑ n ∈ Finset.range N, ∑ p ∈ box, if p.1+p.2=n then φ p else 0 := by
      exact Finset.sum_congr rfl fun n hn => by rw [e n hn,Finset.sum_filter]
    _ = ∑ p ∈ box, φ p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      rintro ⟨i,j⟩ _
      simp only [Finset.sum_ite_eq,Finset.mem_range]
      split
      · rfl
      exact (vanish i j (by omega)).symm
    _ = _ := Finset.sum_product _ _ _

abbrev series (f : MvPowerSeries σ R) := rescale f (exp (MvPowerSeries σ R))

lemma vanish {f : MvPowerSeries σ R} {m n : ℕ} (z : MvPowerSeries.constantCoeff f ^ m = 0)
    {d : σ →₀ ℕ} (h : m + d.degree ≤ n) :
    MvPowerSeries.coeff d (coeff n (series f)) = 0 := by
  rw [series, coeff_rescale, ← map_exp (algebraMap R (MvPowerSeries σ R)), coeff_map,
    mul_comm, ← Algebra.smul_def, MvPowerSeries.coeff_smul,
    MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent z h, mul_zero]

lemma take_coeff {f : MvPowerSeries σ R} {m N : ℕ} (z : MvPowerSeries.constantCoeff f ^ m = 0)
    (d : σ →₀ ℕ) (h : m + d.degree ≤ N) :
    MvPowerSeries.coeff d (subst f (exp R)) =
      ∑ n ∈ Finset.range N, MvPowerSeries.coeff d (coeff n (series f)) := by
  have hs : HasSubst f := ⟨m,z⟩
  rw [coeff_subst hs, finsum_eq_sum_of_support_subset _ (s := Finset.range N) ?_]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [series, coeff_rescale, ← map_exp (algebraMap R (MvPowerSeries σ R)), coeff_map,
      mul_comm, ← Algebra.smul_def, MvPowerSeries.coeff_smul,smul_eq_mul]
  · intro i hi
    by_contra e
    have k : m + d.degree ≤ i := h.trans (not_lt.mp (mt Finset.mem_range.mpr e))
    exact hi (by simp [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent z k])


/-- The coefficient at d needs only finitely many terms in each expansion. -/
theorem law {f g : MvPowerSeries σ R} (hf : HasSubst f) (hg : HasSubst g) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) := by
  classical
  obtain ⟨k,hk⟩ := hf.add hg
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  apply MvPowerSeries.ext
  intro d
  let N := k+m+n+2*d.degree
  let T (v : MvPowerSeries σ R) := ∑ i ∈ Finset.range N, coeff i (series v)
  have prod (i j : ℕ) (high : N ≤ i+j) :
      MvPowerSeries.coeff d (coeff i (series f) * coeff j (series g)) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have le : u.1 ≤ d ∧ u.2 ≤ d :=
      ⟨(Finset.mem_antidiagonal.mp hu) ▸ le_self_add,(Finset.mem_antidiagonal.mp hu) ▸ le_add_self⟩
    have ha := Finsupp.degree_mono le.1
    have hb := Finsupp.degree_mono le.2
    by_cases hi : m + u.1.degree ≤ i
    · rw [vanish hm hi,zero_mul]
    have hj : n + u.2.degree ≤ j := by unfold N at high;omega
    rw [vanish hn hj,mul_zero]
  calc
    _ = MvPowerSeries.coeff d (T f * T g) := by
      rw [take_coeff hk d (show k+d.degree ≤ N by unfold N;omega),show
        series (f+g) = series f * series g from (exp_mul_exp_eq_exp_add _ _).symm]
      simp only [T,coeff_mul,map_sum,Finset.sum_mul,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact diagonals N (fun p => MvPowerSeries.coeff d
        (coeff p.1 (series f) * coeff p.2 (series g))) prod
    _ = _ := by
      rw [MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have le : u.1 ≤ d ∧ u.2 ≤ d :=
        ⟨(Finset.mem_antidiagonal.mp hu) ▸ le_self_add,(Finset.mem_antidiagonal.mp hu) ▸ le_add_self⟩
      have ha := Finsupp.degree_mono le.1
      have hb := Finsupp.degree_mono le.2
      rw [take_coeff hm u.1 (show m+u.1.degree ≤ N by unfold N;omega),
        take_coeff hn u.2 (show n+u.2.degree ≤ N by unfold N;omega)]
      simp only [T,map_sum]

end
end FiniteExponential

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ : Type*}

/-- Each coefficient of the exponential identity is a finite convolution. -/
theorem subst_exp_add {f g : MvPowerSeries σ R} (hf : HasSubst f) (hg : HasSubst g) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) :=
  FiniteExponential.law hf hg

omit [Algebra ℚ R] in
theorem subst_rescale (r : R) {f : MvPowerSeries σ R} (hf : HasSubst f)
    (g : PowerSeries R) :
    subst f (rescale r g) = subst (r • f) g := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' r) hf, subst_smul hf, subst_X hf]

end OAI.NumberTheory.ExtendedRiemannHypothesis
