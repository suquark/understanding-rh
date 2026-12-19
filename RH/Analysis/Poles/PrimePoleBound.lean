import RH.Analysis.Poles.CircleBound
import RH.Analysis.Poles.PrimePoleOscillation
import RH.Analysis.Poles.PrimeSignalInput

/-! Coefficient estimate for the translated prime sum. -/
noncomputable section
open scoped ComplexConjugate
namespace Disk.PrimePoles

private def difference (α c u : ℝ) (a : ℂ) (k : ℕ) :=
  ((primeSum α c u k : ℂ) - (c:ℂ)) -
      poleTerm α c u a k - poleTerm α c u (conj a) k

variable {α R c u : ℝ} {a : ℂ}

private lemma Pair.series (h : Pair α a R) (D : PrimeExtension) (hc : 0 < c)
    (hu : 0 ≤ u) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => difference α c u a k * z^k) (rest D α c u a z) := by
  have hb : ‖z‖ < ‖conj a‖ := by simpa using hz.trans h.outer
  rw [← h.identity D c u hz]
  have he := ((primeGenerator D h.positive hc.le hu hz).sub
    (Poles.simple_series (hz.trans h.outer) (residue α c u a))).sub
    (Poles.simple_series hb (residue α c u (conj a)))
  exact he.congr_fun (by intro k; simp only [difference,poleTerm,sub_mul])

theorem translated_bound : PrimeWaveBound := by
  intro α c a R ha hc h1 hg hR hi hr hz ho
  have h : Pair α a R := ⟨by linarith,h1,hg,hR,hi,hr,hz,ho⟩
  obtain ⟨D⟩ := primeExtension_exists
  obtain ⟨L,θ,hL,hθ⟩ := h.oscillation hc
  obtain ⟨M,hM,hm⟩ := h.uniform_rest D c
  refine ⟨L,M,α*(R-1),θ,hL,hM,?_⟩
  intro u hu k
  have he := Poles.cauchy_bound (h1.trans hg) (h.analytic_rest D c u) (hm u hu)
    (h.series D hc hu) k
  have hs := (neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans he)
  rw [← hθ u k]
  simp only [difference,Complex.sub_re,Complex.ofReal_re] at hs
  linarith only [hs]
end Disk.PrimePoles
