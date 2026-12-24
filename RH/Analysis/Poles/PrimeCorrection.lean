import RH.Analysis.Windows.DirectDirichlet

/-! Subtract the square-indexed von Mangoldt series. The majorant proof
adapts RH.Analysis.Windows.DirectDirichlet.Ordinary.abscissa from v2. -/
noncomputable section
open scoped Classical Topology
open ArithmeticFunction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.PrimeRadius

def oddCorrection (n : ℕ) : ℂ :=
  if n ∈ Set.range (fun i : ℕ => i^2) then 0 else correction n

lemma odd_abscissa : LSeries.abscissaOfAbsConv oddCorrection ≤ ((1/3 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro σ hσ
  let t := σ + 2/3
  let r := (2:ℝ) ^ (-(1/3:ℝ))
  let b := fun k : ℕ => r ^ (k-2)
  have r0 : 0 ≤ r := by unfold r; positivity
  have hb : Summable b := by
    rw [← summable_nat_add_iff 2]
    simpa [b] using summable_geometric_of_lt_one r0
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have ha : Summable fun p : Nat.Primes =>
      ‖LSeries.term (fun n => (vonMangoldt n:ℂ)) (t:ℂ) p.val‖ :=
    (LSeriesSummable_vonMangoldt (s:=t) (show 1 < t by unfold t; linarith)).norm.subtype _
  have hf : Function.support (LSeries.term oddCorrection (σ:ℂ)) ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    apply hn
    simp [LSeries.term_def,oddCorrection,correction,vonMangoldt_eq_zero_iff.mpr h]
  suffices H : Summable ((LSeries.term oddCorrection (σ:ℂ) ∘ Subtype.val) ∘
      Nat.Primes.prodNatEquiv) from
    ((hasSum_subtype_iff_of_support_subset hf).mp
      (Nat.Primes.prodNatEquiv.hasSum_iff.mp H.hasSum)).summable
  refine (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => pow_nonneg r0 _)).of_norm_bounded ?_
  rintro ⟨p,k⟩
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 := zero_lt_one.trans hp
  simp only [Function.comp_apply,Nat.Primes.prodNatEquiv_apply,LSeries.norm_term_eq,
    ite_eq_right p.prop.ne_zero,ite_eq_right (pow_ne_zero _ p.prop.ne_zero),Complex.ofReal_re]
  by_cases sq : p.val^(k+1) ∈ Set.range (fun i : ℕ => i^2)
  · simp only [oddCorrection,ite_eq_left sq,norm_zero,zero_div]
    positivity
  rw [oddCorrection,ite_eq_right sq]
  cases k with
  | zero =>
    simp only [zero_add,pow_one,correction,ite_eq_left p.prop,norm_div,Complex.norm_natCast,
      b,Nat.zero_sub,pow_zero,mul_one,← div_mul_eq_div_div]
    rw [show (p.val:ℝ) * (p.val:ℝ)^σ = (p.val:ℝ)^(1+σ) by
      rw [Real.rpow_add hp0,Real.rpow_one]]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hp.le (by unfold t; linarith))
  | succ k =>
    obtain ⟨k,rfl⟩ : ∃ j : ℕ, k = j+1 := by
      cases k with
      | zero => exact False.elim (sq ⟨p.val,rfl⟩)
      | succ k => exact ⟨k,rfl⟩
    rw [correction,ite_eq_right (Nat.Prime.not_prime_pow (by omega)),vonMangoldt_apply_pow
      (by omega),Nat.cast_pow,← Real.rpow_natCast_mul hp0.le]
    unfold b r
    rw [show k+1+1-2 = k by omega,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv,← div_mul_eq_div_div]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    calc
      _ ≤ (p.val:ℝ)^t * (p.val:ℝ)^((1/3:ℝ)*k) := by
        gcongr
        exact_mod_cast p.prop.two_le
      _ ≤ _ := by
        rw [← Real.rpow_add hp0]
        apply Real.rpow_le_rpow_of_exponent_le hp.le
        unfold t
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem square_sum {s : ℂ} (hs : 1/2 < s.re) :
    HasSum (fun n : ℕ => LSeries.term correction s n - LSeries.term oddCorrection s n)
      (-logDeriv riemannZeta (2*s)) := by
  have h : 1 < (2*s).re := by simp; linarith
  have k := Nat.pow_left_injective (show (2:ℕ) ≠ 0 by decide)
  refine (k.hasSum_iff ?_).mp ?_
  · intro n hn
    simp [LSeries.term_def,oddCorrection,hn]
  · rw [logDeriv_apply,← neg_div,← LSeries_vonMangoldt_eq_deriv_riemannZeta_div h]
    apply (LSeriesSummable_vonMangoldt h).LSeriesHasSum.congr_fun
    intro n
    have hs' : n^2 ∈ Set.range (fun i : ℕ => i^2) := ⟨n,rfl⟩
    by_cases e : n = 0
    · subst n
      simp [LSeries.term_def]
    simp only [Function.comp_apply,LSeries.term_of_ne_zero e,
      LSeries.term_of_ne_zero (pow_ne_zero _ e),oddCorrection,ite_eq_left hs',zero_div,sub_zero]
    rw [correction,ite_eq_right (Nat.Prime.not_prime_pow (by omega)),vonMangoldt_apply_pow
      (by omega),Nat.cast_pow,← Complex.natCast_cpow_natCast_mul]
    norm_num

theorem split_correction {s : ℂ} (hs : 1/2 < s.re) :
    LSeries correction s = -logDeriv riemannZeta (2*s) + LSeries oddCorrection s := by
  have h₁ := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (f:=correction) (s:=s) (abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  have h₂ := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (f:=oddCorrection) (s:=s) (odd_abscissa.trans_lt
      (EReal.coe_lt_coe_iff.mpr (by linarith : 1/3 < s.re)))
  exact sub_eq_iff_eq_add.mp ((h₁.LSeriesHasSum.sub h₂.LSeriesHasSum).unique (square_sum hs))

end Disk.PrimeRadius
