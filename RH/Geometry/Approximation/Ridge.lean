module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Second

/-! # A finite upper offer for a tent on an arbitrary line -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseInsertion.Setup BoseMeasure
open scoped RealInnerProductSpace

variable {t r s b : ℝ} {f g : PL}

lemma Paid.zero (t : ℝ) : Paid t 0 0 :=
  ⟨0,⟨[],[],by simp,by simp,by simp,by simp⟩,le_rfl⟩

lemma Paid.mono (h : Paid t f r) (hg : g ≤ f) (hs : r ≤ s) : Paid t g s := by
  obtain ⟨u,hu,hr⟩ := h
  exact ⟨u,offers.weaken hu hg,hr.trans hs⟩

lemma Paid.add (h : Paid t f r) (k : Paid t g s) : Paid t (f + g) (r + s) := by
  obtain ⟨u,hu,hr⟩ := h
  obtain ⟨v,hv,hs⟩ := k
  exact ⟨u+v,offers.add hu hv,add_le_add hr hs⟩

lemma Paid.sum {ι : Type} (s : Finset ι) {f : ι → PL} {c : ι → ℝ}
    (h : ∀ i, Paid t (f i) (c i)) : Paid t (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Paid.zero t
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

def ridge (v : Plane) (b r n : ℝ) : PL :=
  n • ((ramp v (b-r) + ramp v (b+r)) + (-ramp v b + -ramp v b))

lemma ridge_eval (v : Plane) (x : Plane) {n : ℝ} (hr : 0 < r) (hn : 0 < n) :
    ridge v b r n x = max (n*r - n * |⟪v,x⟫ - b|) 0 := by
  simp only [ridge,PL.smul_apply,PL.add_apply,PL.neg_apply,ramp_eval]
  generalize ⟪v,x⟫ = y
  suffices h : max (y-(b-r)) 0 + max (y-(b+r)) 0 +
      (-max (y-b) 0 + -max (y-b) 0) = max (r - |y-b|) 0 by
    rw [h,mul_max_of_nonneg _ _ hn.le,mul_zero,mul_sub]
  rw [abs_eq_max_neg]
  grind

private def phi (t : ℝ) (v : Plane) (b : ℝ) := ‖v‖ * potential t (b/‖v‖)

private lemma cost_eq (v : Plane) : wireQuote t ⟨v,-b⟩ = phi t v b := by
  simp only [wireQuote,phi,potential,neg_div,one_div,Real.log_inv]
  rw [div_right_comm b t ‖v‖]

private lemma plus (v : Plane) (hb : 0 < b) : phi t v b ∈ offers t (ramp v b) := by
  refine ⟨[],[⟨v,-b⟩],by simp,?_,?_,?_⟩
  · simpa
  · simp [ramp]
  · simp [cost_eq]

private lemma minus (v : Plane) (hb : 0 < b) : -phi t v b ∈ offers t (-ramp v b) := by
  refine ⟨[⟨v,-b⟩],[],?_,by simp,?_,?_⟩
  · simpa
  · simp [ramp]
  · simp [cost_eq]

private lemma phi_diff (v : Plane) (ht : 0 < t) (hr : 0 < r) (hb : 2*r ≤ b) :
    phi t v (b-r) + phi t v (b+r) - 2 * phi t v b ≤ 4 * ‖v‖ * r^2 / b^2 := by
  have bp : 0 < b := by linarith
  unfold phi
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h]; simp
  have e := Second.difference ht (div_pos hr h)
    (b := b/‖v‖) (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hb h.le)
  rw [sub_div,add_div, ← mul_add, mul_left_comm 2, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left e h.le).trans_eq (by field_simp)

theorem paid_ridge (v : Plane) {K n : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hn : 0 < n) (hb : 2*r ≤ b) (hk : n*r = K) :
    Paid t (ridge v b r n) ((4*K*‖v‖/b^2)*r) := by
  have bp : 0 < b := by linarith
  have a := offers.add (plus (t:=t) v (show 0 < b-r by linarith))
    (plus v (show 0 < b+r by linarith))
  have m := minus (t:=t) v bp
  refine ⟨_,offers.smul (offers.add a (offers.add m m)) hn.le,?_⟩
  apply le_trans _ (le_of_eq (show n*(4*‖v‖*r^2/b^2) = _ by rw [← hk]; ring))
  apply mul_le_mul_of_nonneg_left _ hn.le
  linarith only [phi_diff v ht hr hb]

end OAI.NumberTheory.ExtendedRiemannHypothesis
