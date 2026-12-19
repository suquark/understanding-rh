module
public import RH.Geometry.Integration.Waves

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace ArcCost

def point (r x : ℝ) : Plane := r • !₂[cos x,sin x]

lemma point_norm (r x : ℝ) : ‖point r x‖ = |r| := by
  unfold point
  rw [norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [cos_sq_add_sin_sq]

lemma coordinates {v : Plane} (hv : v ≠ 0) :
    ∃ d : ℝ, -π ≤ d ∧ d ≤ π ∧ v 0 = ‖v‖ * cos d ∧ v 1 = ‖v‖ * sin d := by
  have h : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp
  have k := norm_pos_iff.mpr hv
  let a := arccos (v 0/‖v‖)
  have ha : 0 ≤ a := arccos_nonneg _
  have hb : a ≤ π := arccos_le_pi _
  have hc : v 0 = ‖v‖ * cos a := by
    have hn : |v 0| ≤ ‖v‖ := by
      nlinarith only [h,sq_nonneg (v 1),sq_abs (v 0),abs_nonneg (v 0),k]
    have hh := abs_le.mp hn
    unfold a
    rw [cos_arccos ((le_div_iff₀ k).mpr (by linarith)) ((div_le_iff₀ k).mpr (by linarith))]
    field_simp
  have hs : |v 1| = ‖v‖ * sin a := by
    have e : (v 1)^2 = (‖v‖ * sin a)^2 := by
      rw [hc] at h
      linear_combination -h - ‖v‖^2 * sin_sq_add_cos_sq a
    rw [← Real.sqrt_sq_eq_abs,e,sqrt_sq (mul_nonneg k.le (sin_nonneg_of_nonneg_of_le_pi ha hb))]
  rcases le_total 0 (v 1) with h|h
  · exact ⟨a,by linarith,hb,hc,by rwa [abs_of_nonneg h] at hs⟩
  · exact ⟨-a,by linarith,by linarith,by rwa [cos_neg],by
      rw [abs_of_nonpos h] at hs; rw [sin_neg,mul_neg,← hs,neg_neg]⟩

lemma charge_total {r : ℝ} (hr : 0 < r) {p : Pair} (hp : p.b ≤ 0) :
    Total 0 (2*π) (fun θ => (p (point r θ))⁺) (2*charge p r) := by
  by_cases z : p.site = 0
  · simpa [charge,Pair.apply_def,z,posPart_eq_zero.mpr hp] using Total.zero 0 (2*π)
  obtain ⟨d,hd,he,c,s⟩ := coordinates z
  have hn := norm_pos_iff.mpr z
  have h := (wave hr (div_nonneg (neg_nonneg.mpr hp) hn.le) hd he).scale ‖p.site‖
  rw [mul_left_comm] at h
  apply h.congr
  intro x _
  have e : ‖p.site‖ * (r * cos (x-d) - (-p.b/‖p.site‖)) = p (point r x) := by
    rw [Pair.apply_def,PiLp.inner_apply,Fin.sum_univ_two,c,s,cos_sub]
    simp [point]
    field_simp
    ring
  rw [← e,posPart_def,posPart_def,mul_max_of_nonneg _ _ hn.le,mul_zero]

lemma bill_total {A : List Pair} (h : ∀ p ∈ A, p.b < 0) {r : ℝ} (hr : 0 < r) :
    Total 0 (2*π) (fun θ => hinges A (point r θ)) (2*bill A r) := by
  induction A with
  | nil => simpa [bill] using Total.zero 0 (2*π)
  | cons p A ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons,show bill (p::A) r = charge p r + bill A r from rfl,mul_add]
    exact (charge_total hr h.1.le).add (ih h.2)

lemma Total.sub {a b v w : ℝ} {f g : ℝ → ℝ}
    (u : Total a b f v) (q : Total a b g w) :
    Total a b (fun x => f x - g x) (v-w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using u.add (q.scale (-1))

end ArcCost
