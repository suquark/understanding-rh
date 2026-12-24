import Supplement.Recovery.RecoveryWave

/-! Recovery of a conjugate pair from the four coefficients at one shift. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Disk.PrimePoles Disk.PrimeRadius Metric OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.Recovery

def restoreZero (α : ℝ) (x : ℂ) := 1 + (α:ℂ) - (α:ℂ) / x

lemma restore_limit {α : ℝ} {a : ℂ} (ha : a ≠ 0)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 a⁻¹)) :
    Tendsto (fun n => restoreZero α (z n)) atTop (𝓝 (arg α a)) := by
  have h : ContinuousAt (restoreZero α) a⁻¹ := by
    unfold restoreZero
    fun_prop (disch := exact inv_ne_zero ha)
  have eq : restoreZero α a⁻¹ = arg α a := by rw [restoreZero,arg,div_inv_eq_mul];ring
  rw [←eq]
  exact h.tendsto.comp hz

def Result (α c : ℝ) (a : ℂ) : Prop :=
  (∀ᶠ n in atTop, Roots (data α c n)) ∧
  Tendsto (fun n => lower (data α c n)) atTop (𝓝 a⁻¹) ∧
  Tendsto (fun n => conj (lower (data α c n))) atTop (𝓝 (conj a)⁻¹) ∧
  Tendsto (fun n => restoreZero α (lower (data α c n))) atTop (𝓝 (arg α a)) ∧
  Tendsto (fun n => restoreZero α (conj (lower (data α c n)))) atTop (𝓝 (arg α (conj a))) ∧
  riemannZeta (arg α a) = 0 ∧ riemannZeta (arg α (conj a)) = 0

theorem recover_nearest (rh : RiemannHypothesis) {α c : ℝ} (ha : 0 < α)
    (hc : 0 < c) {a : ℂ} (h : Nearest α a) : Result α c a := by
  obtain ⟨hn,est⟩ := h.asymptotic rh ha hc
  have ne : a ≠ 0 := fun e => h.pos.ne' (congrArg Complex.im e)
  have neg : a⁻¹.im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h.pos) (Complex.normSq_pos.mpr ne)
  obtain ⟨hr,lo,high⟩ := est.roots hn neg
  rw [map_inv₀] at high
  have nbar : conj a ≠ 0 := by simpa using ne
  exact ⟨hr,lo,high,restore_limit (α:=α) ne lo,restore_limit (α:=α) nbar high,
    h.root,conj_root h.root⟩

theorem four_coefficients (rh : RiemannHypothesis) {α c : ℝ} (ha : 0 < α) (hc : 0 < c)
    (hit : ∃ z : ℂ, ‖z‖ < outer α ∧ ¬AnalyticAt ℂ (seriesValue α c 0) z) :
    ∃ a : ℂ, ‖a‖ < outer α ∧ 0 < a.im ∧
      (¬AnalyticAt ℂ (seriesValue α c 0) a) ∧
      (∀ z : ℂ, ‖z‖ < outer α → ¬AnalyticAt ℂ (seriesValue α c 0) z → ‖a‖ ≤ ‖z‖) ∧
      Result α c a := by
  obtain ⟨z,hz,h0⟩ := hit
  obtain ⟨a,h⟩ := nearest ha ⟨z,hz,(singular_iff rh ha hc 0 hz).mp h0⟩
  exact ⟨a,h.inside,h.pos,(singular_iff rh ha hc 0 h.inside).mpr h.root,
    fun w hw e => h.least w hw ((singular_iff rh ha hc 0 hw).mp e),recover_nearest rh ha hc h⟩

/-- Equality with the displayed prime observations, without any choice of a pole. -/
theorem data_at_log {q : ℝ} (hq : 1 < q) (α : ℝ) (n j : ℕ) :
    let u : ℝ := ⌊Real.sqrt (n:ℝ)⌋₊
    data α (Real.log q) n j =
      primeSum α (Real.log q) u (n+j) - Real.log q +
        (Real.sqrt q-1)*Real.exp (u/2)/(wall α)^(n+j+1) := by
  have he : Real.exp (Real.log q/2) = Real.sqrt q := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    congr 1
    ring
  rw [data,coeff,shift_eq,he]

end Disk.Recovery
end
