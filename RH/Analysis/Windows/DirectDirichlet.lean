module

public import RH.Analysis.Windows.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Subtract one absolutely convergent Dirichlet series from −ζ'/ζ. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Ordinary
open scoped Classical Topology LSeries.notation
open Filter ArithmeticFunction

/-- Removing this term from Λ leaves exactly (1−1/p) log p at primes. -/
def correction (n : ℕ) : ℂ :=
  if n.Prime then (vonMangoldt n : ℂ) / n else vonMangoldt n

/-- At p the correction is log p / p. At p^(k+2) it is log p.
After division by n^σ, a common majorant is log p / p^(σ+1/2)
times 1 in the first case and 2^(−k/2) in the second. -/
lemma abscissa : LSeries.abscissaOfAbsConv correction ≤ ((1/2 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro σ hσ
  let t := σ + 1/2
  let r := (2:ℝ) ^ (-(1/2:ℝ))
  let b := fun k : ℕ => r ^ (k-1)
  have r0 : 0 ≤ r := by unfold r; positivity
  have hb : Summable b := by
    rw [← summable_nat_add_iff 1]
    simpa [b] using summable_geometric_of_lt_one r0
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have ha : Summable fun p : Nat.Primes =>
      ‖LSeries.term (fun n => (vonMangoldt n:ℂ)) (t:ℂ) p.val‖ :=
    (LSeriesSummable_vonMangoldt (s:=t) (show 1 < t by unfold t; linarith)).norm.subtype _
  have hf : Function.support (LSeries.term correction (σ:ℂ)) ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    apply hn
    simp [LSeries.term_def,correction,vonMangoldt_eq_zero_iff.mpr h]
  suffices H : Summable ((LSeries.term correction (σ:ℂ) ∘ Subtype.val) ∘
      Nat.Primes.prodNatEquiv) from
    ((hasSum_subtype_iff_of_support_subset hf).mp
      (Nat.Primes.prodNatEquiv.hasSum_iff.mp H.hasSum)).summable
  refine (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => pow_nonneg r0 _)).of_norm_bounded ?_
  rintro ⟨p,k⟩
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 := zero_lt_one.trans hp
  simp only [Function.comp_apply,Nat.Primes.prodNatEquiv_apply,LSeries.norm_term_eq,
    ite_eq_right p.prop.ne_zero,ite_eq_right (pow_ne_zero _ p.prop.ne_zero),Complex.ofReal_re]
  cases k with
  | zero =>
    simp only [zero_add,pow_one,correction,ite_eq_left p.prop,norm_div,Complex.norm_natCast,
      b,Nat.zero_sub,pow_zero,mul_one,← div_mul_eq_div_div]
    rw [show (p.val:ℝ) * (p.val:ℝ)^σ = (p.val:ℝ)^(1+σ) by
      rw [Real.rpow_add hp0,Real.rpow_one]]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hp.le (by unfold t; linarith))
  | succ k =>
    rw [correction,ite_eq_right (Nat.Prime.not_prime_pow (by omega)),vonMangoldt_apply_pow
      (by omega),Nat.cast_pow,← Real.rpow_natCast_mul hp0.le]
    unfold b r
    rw [Nat.add_sub_cancel,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv,← div_mul_eq_div_div]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    calc
      _ ≤ (p.val:ℝ)^t * (p.val:ℝ)^((1/2:ℝ)*k) := by
        gcongr
        exact_mod_cast p.prop.two_le
      _ ≤ _ := by
        rw [← Real.rpow_add hp0]
        apply Real.rpow_le_rpow_of_exponent_le hp.le
        unfold t
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) k]

lemma exact_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => (dLog p:ℂ) * Complex.exp ((1-s)*Real.log p.val))
      (-logDeriv riemannZeta s - LSeries correction s) := by
  let f := LSeries.term (fun n => (vonMangoldt n:ℂ)) s - LSeries.term correction s
  have h : HasSum f (-logDeriv riemannZeta s - LSeries correction s) := by
    have ha := abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : 1/2 < s.re))
    rw [logDeriv_apply,← neg_div,← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    exact HasSum.sub (LSeriesSummable_vonMangoldt hs).LSeriesHasSum
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha).LSeriesHasSum
  have hf : Function.support f ⊆ {n | n.Prime} := by
    intro n hn
    by_contra h
    change ¬ Nat.Prime n at h
    apply hn
    simp [f,LSeries.term_def,correction,h]
  refine ((hasSum_subtype_iff_of_support_subset hf).mpr h).congr_fun fun p => ?_
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have hn : (p.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hpr : Nat.Prime p.val := p.property
  simp only [Function.comp_apply,f,Pi.sub_apply,LSeries.term_of_ne_zero p.prop.ne_zero,
    correction,ite_eq_left hpr,vonMangoldt_apply_prime p.prop,dLog]
  rw [Complex.cpow_def_of_ne_zero hn,sub_mul,one_mul,Complex.exp_sub,
    ← Complex.ofReal_exp,Real.exp_log hp,Complex.ofReal_log hp.le,Complex.ofReal_natCast,mul_comm s]
  push_cast
  field_simp

/-! The entire function ζ₁(s) = (s−1)ζ(s) separates the pole of ζ from its zeros. -/

def count (s : ℂ) : ℕ := analyticOrderNatAt riemannZeta₁ s

def residue (s : ℂ) : ℂ := (if s = 1 then 1 else 0) - count s

private lemma finite_order (s : ℂ) : analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ s)
  rw [(ha 1 trivial).analyticOrderAt_eq_zero.mpr (by simp [riemannZeta₁_one])]
  simp

lemma count_zero {s : ℂ} : count s = 0 ↔ riemannZeta₁ s ≠ 0 := by
  rw [count,← Nat.cast_inj (R:=ENat),Nat.cast_analyticOrderNatAt (finite_order s),
    Nat.cast_zero,(differentiable_riemannZeta₁.analyticAt s).analyticOrderAt_eq_zero]

lemma count_away {s : ℂ} (hs : s ≠ 1) : count s = 0 ↔ riemannZeta s ≠ 0 := by
  rw [count_zero,riemannZeta_eq_inv_sub_mul hs,mul_ne_zero_iff]
  simp [sub_ne_zero.mpr hs]

lemma boundary {s : ℂ} (hs : 1 ≤ s.re) :
    residue s = if s = 1 then 1 else 0 := by
  have hc : count s = 0 := by
    by_cases h : s = 1
    · rw [h,count_zero,riemannZeta₁_one]; exact one_ne_zero
    exact (count_away h).mpr (riemannZeta_ne_zero_of_one_le_re hs)
  simp [residue,hc]

/-- Store the finite part at a zero, so removing its pole gives an analytic function. -/
private def regular (s : ℂ) :=
  limUnder (𝓝[≠] s) (fun z => logDeriv riemannZeta₁ z - (count s:ℂ)/(z-s))

private lemma regular_eq {s : ℂ} (hn : riemannZeta₁ s ≠ 0) :
    regular s = logDeriv riemannZeta₁ s := by
  have ha := differentiable_riemannZeta₁.analyticAt s
  have hc : ContinuousAt (logDeriv riemannZeta₁) s := (ha.deriv.div ha hn).continuousAt
  simpa [regular,count_zero.mpr hn] using
    (continuousAt_iff_punctured_nhds.mp hc).limUnder_eq

private lemma analytic_regular (s : ℂ) :
    AnalyticAt ℂ (fun z => regular z - (count s:ℂ)/(z-s)) s := by
  obtain ⟨g,hg,hn,h⟩ := (differentiable_riemannZeta₁.analyticAt s).analyticOrderAt_ne_top.mp
    (finite_order s)
  have hl : riemannZeta₁ =ᶠ[𝓝[≠] s] fun z => (z-s)^count s * g z :=
    by simpa only [count,smul_eq_mul] using
      h.filter_mono (show 𝓝[≠] s ≤ 𝓝 s from nhdsWithin_le_nhds)
  have he : ∀ᶠ z in 𝓝[≠] s, riemannZeta₁ z ≠ 0 ∧
      logDeriv riemannZeta₁ z - (count s:ℂ)/(z-s) = logDeriv g z := by
    filter_upwards [hl,logDeriv_congr_nhdsNE hl,self_mem_nhdsWithin,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with z h₁ h₂ (hz : z ≠ s) ha hne
    have hp := pow_ne_zero (count s) (sub_ne_zero.mpr hz)
    refine ⟨h₁.symm ▸ mul_ne_zero hp hne,?_⟩
    rw [h₂,logDeriv_fun_mul (f:=fun w => (w-s)^count s) (g:=g) z hp hne
      (by fun_prop) ha.differentiableAt,logDeriv_fun_pow (f:=fun w => w-s) (by fun_prop),
      show logDeriv (fun w => w-s) z = 1/(z-s) by
        rw [logDeriv_apply,deriv_sub_const,deriv_id'']]
    ring
  have hA : AnalyticAt ℂ (logDeriv g) s := hg.deriv.div hg hn
  have hv : regular s = logDeriv g s :=
    ((continuousAt_iff_punctured_nhds.mp hA.continuousAt).congr'
      (he.mono fun z hz => hz.2.symm)).limUnder_eq
  apply hA.congr
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  by_cases eq : z = s
  · subst z; simp [hv]
  rw [regular_eq (hz eq).1,(hz eq).2]

lemma weighted :
    HasResidues (fun p => dLog p) residue := by
  refine ⟨fun s => 1/(s-1) - regular s - LSeries correction s, fun z hz => ?_, fun z hz => ?_⟩
  · have hc := LSeries_analyticOnNhd correction z (abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
    by_cases h : z = 1
    · subst z
      apply ((analytic_regular 1).neg.sub hc).congr
      exact Eventually.of_forall fun w => by simp [residue]; ring
    apply ((((analyticAt_const (v:=(1:ℂ))).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr h)).sub (analytic_regular z)).sub hc).congr
    exact Eventually.of_forall fun w => by simp [residue,h]; ring
  · have hn : z ≠ 1 := by intro h; simp [h] at hz
    refine ⟨by simp [boundary hz.le,hn], ?_⟩
    have hζ := riemannZeta_ne_zero_of_one_le_re hz.le
    have he : riemannZeta₁ =ᶠ[𝓝 z] fun s => (s-1)*riemannZeta s := by
      filter_upwards [isOpen_ne.mem_nhds hn] with s (hs : s ≠ 1)
      rw [riemannZeta_eq_inv_sub_mul hs,mul_inv_cancel_left₀ (sub_ne_zero.mpr hs)]
    beta_reduce
    rw [regular_eq (count_zero.mp ((count_away hn).mpr hζ)),
      show logDeriv riemannZeta₁ z = logDeriv (fun s => (s-1)*riemannZeta s) z by
        rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,he.self_of_nhds],
      logDeriv_fun_mul (f:=fun w => w-1) (g:=riemannZeta) z (sub_ne_zero.mpr hn) hζ
        (by fun_prop) (differentiableAt_riemannZeta hn),
      show logDeriv (fun w => w-1) z = 1/(z-1) by
        rw [logDeriv_apply,deriv_sub_const,deriv_id''],show ∀ a b : ℂ, a - (a + b) = -b by intros; ring]
    exact exact_sum hz

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Ordinary
