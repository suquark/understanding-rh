import RH.Analysis.Poles.NearestZeros

noncomputable section
open scoped ComplexConjugate
namespace Disk

/-- If the real parts differ, this is the only parameter for which the
two squared distances can agree. The case of equal real parts is handled directly. -/
def tie (s t : ℂ) : ℝ :=
  ((1 - s.re) ^ 2 + s.im ^ 2 - ((1 - t.re) ^ 2 + t.im ^ 2)) /
    (2 * (s.re - t.re))

theorem equal_radii {α : ℝ} (hp : 0 < α) {s t : ℂ}
    (hn : α ≠ tie s t) (he : ‖point α s‖ = ‖point α t‖) :
    s = t ∨ s = conj t := by
  have e := squared hp s
  rw [he,squared hp t] at e
  by_cases hs : s.re = t.re
  · rw [hs] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s.im ^ 2 = t.im ^ 2 by linarith only [e]) with h|h
    · exact Or.inl (Complex.ext hs h)
    · exact Or.inr (Complex.ext hs h)
  · exfalso
    apply hn
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (sub_ne_zero.mpr hs))).mpr
    linarith only [e]

/-- The disk is chosen before the parameter. Removing one number for each
ordered pair leaves an admissible parameter in any nonempty open interval. -/
theorem choose_alpha (Z : Finset ℂ) (A : ℝ) (ha : 0 < A) :
    ∃ α : ℝ, A < α ∧ α < A + 1 ∧
      ∀ s ∈ Z, ∀ t ∈ Z, ‖point α s‖ = ‖point α t‖ → s = t ∨ s = conj t := by
  classical
  let F := (Z ×ˢ Z).image fun e => tie e.1 e.2
  obtain ⟨α,⟨hl,hu⟩,h⟩ := (Set.Ioo_infinite (show A < A+1 by linarith)).exists_notMem_finset F
  refine ⟨α,hl,hu,fun s hs t ht => equal_radii (ha.trans hl) ?_⟩
  intro he
  apply h
  rw [he]
  exact Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨hs,ht⟩,rfl⟩

/-- Insert the prescribed outer radius before taking a minimum. This handles the
case in which the finite list has no radius strictly above the smallest one. -/
theorem radius_gap (Z : Finset ℂ) (f : ℂ → ℝ) {d b : ℝ} (h : d < b) :
    ∃ R : ℝ, d < R ∧ R < b ∧ ∀ z ∈ Z, f z ≤ R → f z ≤ d := by
  classical
  let W := (Z.image f).filter (fun r => d < r)
  let T := insert b W
  obtain ⟨r,hr,hmin⟩ := T.exists_min_image id ⟨b,Finset.mem_insert_self _ _⟩
  have hd : d < r := by
    rcases Finset.mem_insert.mp hr with e|e
    · exact e.symm ▸ h
    · exact (Finset.mem_filter.mp e).2
  obtain ⟨R,l,u⟩ := exists_between hd
  refine ⟨R,l,u.trans_le (hmin b (Finset.mem_insert_self _ _)),?_⟩
  intro z hz hzR
  by_contra! he
  have hrz : r ≤ f z := hmin _ <| Finset.mem_insert_of_mem <|
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,he⟩
  exact u.not_ge (hrz.trans hzR)

end Disk
