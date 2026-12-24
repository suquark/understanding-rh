import Supplement.Recovery.RecoveryPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stability of the two roots for four successive measurements. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter
namespace Disk.Recovery

variable {d : ℕ → ℕ → ℝ} {A : ℕ → ℂ} {z : ℂ}

theorem ratios {x y : ℝ} {v w g : ℕ → ℝ} (n : ∀ i, g i ≠ 0)
    (hn : Tendsto (fun i => v i / g i) atTop (𝓝 (x*y)))
    (hd : Tendsto (fun i => w i / g i) atTop (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun i => v i / w i) atTop (𝓝 y) := by
  have h := hn.div hd hx
  rw [mul_div_cancel_left₀ _ hx] at h
  apply h.congr'
  filter_upwards with i
  exact div_div_div_cancel_right₀ (n i) (v i) (w i)

def radicand (v : ℕ → ℝ) := Q v - (P v/2)^2
def lower (v : ℕ → ℝ) : ℂ := ↑(P v/2) - ↑(Real.sqrt (radicand v)) * Complex.I

def Roots (v : ℕ → ℝ) : Prop :=
  det v ≠ 0 ∧ (lower v).im < 0 ∧ 0 < (conj (lower v)).im ∧
  ∀ x : ℂ, x^2 - P v*x + Q v = 0 ↔ x = lower v ∨ x = conj (lower v)

lemma factors (v : ℕ → ℝ) (hd : det v ≠ 0) (hr : 0 < radicand v) :
    Roots v := by
  have e : (lower v).im = -Real.sqrt (radicand v) := by simp [lower]
  have hs := Real.sqrt_pos_of_pos hr
  have sum : lower v + conj (lower v) = ↑(P v) := by
    rw [Complex.add_conj]
    simp [lower]
    ring
  have prod : lower v * conj (lower v) = ↑(Q v) := by
    rw [Complex.mul_conj,Complex.normSq_apply,e,neg_mul_neg,Real.mul_self_sqrt hr.le]
    have base : (lower v).re = P v/2 := by simp [lower]
    rw [base,radicand]
    push_cast
    ring
  refine ⟨hd,e.trans_lt (neg_neg_of_pos hs),by rw [Complex.conj_im,e,neg_neg]; exact hs,?_⟩
  intro x
  rw [←sum,←prod,show x^2 - (lower v + conj (lower v))*x + lower v*conj (lower v) =
      (x-lower v)*(x-conj (lower v)) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem Near.ratios (h : Near d A z) (hn : ∀ n, A n ≠ 0) (hz : z.im ≠ 0) :
    (∀ᶠ n in atTop, det (d n) ≠ 0) ∧
    Tendsto (fun n => P (d n)) atTop (𝓝 (2*z.re)) ∧
    Tendsto (fun n => Q (d n)) atTop (𝓝 (‖z‖^2)) := by
  have ht : -4*z.im^2 < 0 := by nlinarith [sq_pos_of_ne_zero hz]
  have ne (i) : ‖A i‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hn i))
  have D := h.minor hn 0 2 1 1 (by decide) (by decide) (by decide) (by decide)
    _ (fun a => wave_det a z)
  have p := h.minor hn 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
    _ (fun a => wave_P a z)
  have q := h.minor hn 1 3 2 2 (by decide) (by decide) (by decide) (by decide)
    _ (fun a => wave_Q a z)
  refine ⟨?_,Recovery.ratios ne p D ht.ne,Recovery.ratios ne q D ht.ne⟩
  filter_upwards [D.eventually (gt_mem_nhds ht)] with n h
  exact fun eq => (show det (d n)/‖A n‖^2 < 0 from h).ne (by rw [eq,zero_div])

theorem Near.roots (h : Near d A z) (hn : ∀ n, A n ≠ 0) (hz : z.im < 0) :
    (∀ᶠ n in atTop, Roots (d n)) ∧
    Tendsto (fun n => lower (d n)) atTop (𝓝 z) ∧
    Tendsto (fun n => conj (lower (d n))) atTop (𝓝 (conj z)) := by
  obtain ⟨D,p,q⟩ := h.ratios hn hz.ne
  have a : Tendsto (fun n => P (d n)/2) atTop (𝓝 z.re) := by
    simpa using p.div_const 2
  have b : Tendsto (fun n => radicand (d n)) atTop (𝓝 (z.im^2)) := by
    have eq : ‖z‖^2-z.re^2=z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
    rw [←eq]
    exact q.sub (a.pow 2)
  have c := (Complex.continuous_ofReal.continuousAt.tendsto.comp a).sub
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp b)).mul_const Complex.I)
  have lo : Tendsto (fun n => lower (d n)) atTop (𝓝 z) := by
    have eq : (z.re:ℂ) - (Real.sqrt (z.im^2):ℂ)*Complex.I = z := by
      rw [Real.sqrt_sq_eq_abs,abs_of_neg hz,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,Complex.re_add_im]
    exact eq ▸ c
  refine ⟨?_,lo,Complex.continuous_conj.continuousAt.tendsto.comp lo⟩
  filter_upwards [D,b.eventually (lt_mem_nhds (sq_pos_of_ne_zero hz.ne))] with n hd hb
  exact factors _ hd hb

end Disk.Recovery
end
