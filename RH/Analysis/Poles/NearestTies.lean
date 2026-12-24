-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.Poles.NearestZeros

noncomputable section
open scoped ComplexConjugate
namespace Disk

/-- A vertical line meets the nearest circle in at most a conjugate pair. -/
theorem equal_pair {z a : ℂ} (hn : ‖z‖ = ‖a‖) (hr : z.re = a.re) :
    z = a ∨ z = conj a := by
  have e : ‖z‖^2 = ‖a‖^2 := congrArg (fun x : ℝ => x^2) hn
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hr] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z.im^2 = a.im^2 by nlinarith only [e]) with h|h
  · exact Or.inl (Complex.ext hr h)
  · exact Or.inr (Complex.ext hr h)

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
