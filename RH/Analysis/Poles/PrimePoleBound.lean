-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.Poles.CircleBound
import RH.Analysis.Poles.PrimePoleOscillation

/-! Subtract the poles on the nearest circle. After division by the
magnitude of the leading exponential, all terms with a smaller real
part tend to zero, uniformly in the coefficient index. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter
namespace Disk.PrimePoles

variable {α R c u : ℝ} {a : ℂ} {S : Finset ℂ}

private def difference (α c u : ℝ) (S : Finset ℂ) (k : ℕ) :=
  ((primeSum α c u k : ℂ) - (c:ℂ)) - ∑ b ∈ S, poleTerm α c u b k

private lemma Pair.series (h : Pair α a R) (H : FirstCircle α a R S)
    (D : PrimeExtension) (hc : 0 < c) (hu : 0 ≤ u) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => difference α c u S k * z^k) (rest D α c u S z) := by
  rw [← h.identity H D c u hz]
  have parts : HasSum (fun k : ℕ => ∑ b ∈ S, poleTerm α c u b k * z^k)
      (∑ b ∈ S, residue α c u b / (z-b)) := by
    exact hasSum_sum (f:=fun b (k : ℕ) => poleTerm α c u b k * z^k)
      (a:=fun b => residue α c u b / (z-b))
      (fun b hb => Poles.simple_series ((hz.trans h.outer).trans_eq (H.norm b hb).symm) _)
  exact ((primeGenerator D h.positive hc.le hu hz).sub parts).congr_fun
    (by intro k; simp only [difference,sub_mul,Finset.sum_mul])

private def relative (α c : ℝ) (a b : ℂ) (u : ℝ) :=
  ‖residue α c 0 b / b‖ * Real.exp ((α*(b.re-a.re))*u)

private theorem relative_eq (b : ℂ) (k : ℕ) (eq : ‖b‖ = ‖a‖) :
    ‖poleTerm α c u b k‖ =
      relative α c a b u * (Real.exp (α*(a.re-1)*u) / ‖a‖^k) := by
  have e : residue α c u b = expo α u b * residue α c 0 b := by
    unfold residue
    rw [weight_shift α c u b]
    ring
  rw [poleTerm,e,norm_div,norm_div,norm_neg,norm_mul,expo_norm,norm_pow,relative,norm_div,eq]
  have m : Real.exp (α*(b.re-1)*u) =
      Real.exp (α*(b.re-a.re)*u) * Real.exp (α*(a.re-1)*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [m]
  ring

/-- The sum of the relative errors on the first circle tends to zero.
The estimate is valid for every coefficient simultaneously. -/
theorem FirstCircle.suppression (H : FirstCircle α a R S) (ha : 0 < α)
    (c : ℝ) (ε : ℝ) (pos : 0 < ε) :
    ∃ B : ℝ, ∀ u ≥ B, ∀ k : ℕ,
      ‖∑ b ∈ (S.erase a).erase (conj a), poleTerm α c u b k‖ ≤
        ε * (Real.exp (α*(a.re-1)*u) / ‖a‖^k) := by
  let F := (S.erase a).erase (conj a)
  have lim (b : ℂ) (hb : b ∈ F) :
      Tendsto (relative α c a b) atTop (𝓝 0) := by
    obtain ⟨n,hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨m,hb''⟩ := Finset.mem_erase.mp hb'
    have neg := mul_neg_of_pos_of_neg ha (sub_neg.mpr (H.right b hb'' m n))
    have sub := tendsto_id.const_mul_atTop_of_neg neg
    unfold relative
    simpa only [mul_zero, Function.comp_apply, id] using
      (Real.tendsto_exp_atBot.comp sub).const_mul ‖residue α c 0 b / b‖
  have sumlim : Tendsto (fun u => ∑ b ∈ F, relative α c a b u) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F (f:=relative α c a) (a:=fun _ => 0) lim
  obtain ⟨B,large⟩ := eventually_atTop.1 (sumlim.eventually (ge_mem_nhds pos))
  refine ⟨B,fun u hu k => (norm_sum_le _ _).trans ?_⟩
  have cap := mul_le_mul_of_nonneg_right (large u hu)
    (show 0 ≤ Real.exp (α*(a.re-1)*u) / ‖a‖^k by positivity)
  rw [Finset.sum_mul] at cap
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) cap
  intro b hb
  exact relative_eq b k (H.norm b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)))


/-- The same threshold in u suffices at every degree where the leading
cosine is positive by the indicated margin. -/
theorem translated_bound (h : Pair α a R) (hc : 0 < c) :
    ∃ L M C θ B : ℝ, 0 < L ∧ 0 ≤ M ∧
      ∀ u : ℝ, 0 ≤ u → B ≤ u → ∀ k : ℕ,
        Real.sqrt 2 / 2 ≤ Real.cos (α*a.im*u + θ - k*a.arg) →
        L * Real.exp (α*(a.re-1)*u) / ‖a‖^k ≤
          primeSum α c u k - c + M * Real.exp (C*u) / R^k := by
  classical
  obtain ⟨S,H⟩ := h.circle
  obtain ⟨D⟩ := primeExtension_exists
  obtain ⟨L,θ,hL,hθ⟩ := h.oscillation hc
  obtain ⟨M,hM,hm⟩ := h.uniform_rest H D c
  obtain ⟨B,hB⟩ := H.suppression h.positive c (L/4) (by positivity)
  refine ⟨L/4,M,α*(R-1),θ,B,by positivity,hM,?_⟩
  intro u hu big k angle
  have he := Poles.cauchy_bound (h.outer.trans h.gap) (h.analytic_rest H D c u) (hm u hu)
    (h.series H D hc hu) k
  have hs := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans he)
  have sub := (neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans (hB u big k))
  have member : conj a ∈ S.erase a :=
    Finset.mem_erase.mpr ⟨h.distinct.symm,H.second⟩
  rw [difference,← Finset.add_sum_erase S _ H.first,← Finset.add_sum_erase _ _ member] at hs
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re] at hs
  have one : (1:ℝ) ≤ Real.sqrt 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  have half : 1/2 ≤ Real.cos (α*a.im*u+θ-k*a.arg) := by linarith only [one,angle]
  have pos := mul_le_mul_of_nonneg_left half
      (show 0 ≤ L * Real.exp (α*(a.re-1)*u) / ‖a‖^k by positivity)
  rw [← hθ u k] at pos
  let X := L / 4 * Real.exp (α*(a.re-1)*u) / ‖a‖^k
  rw [show L / 4 * (Real.exp (α*(a.re-1)*u) / ‖a‖^k) = X by unfold X;ring] at sub
  rw [show L * Real.exp (α*(a.re-1)*u) / ‖a‖^k * (1/2) = 2*X by unfold X;ring] at pos
  change X ≤ _
  linarith only [hs,sub,pos]


end Disk.PrimePoles
