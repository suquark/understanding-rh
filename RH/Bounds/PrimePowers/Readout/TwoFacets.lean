module
public import RH.Geometry.Approximation.Offers
public import RH.Coefficients.Masks.Integrable
public import RH.Coefficients.Masks.Defs

/- One tap and one row determine the reference. Their intercepts can
   have different absolute values, and the row may have zero slope. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace ExactAmounts

lemma single {p : Pair} {k : ℝ} (hk : 0 < k) (hp : p.b < 0) (hf : Flat p.pl⁺) :
    quote k p.pl⁺ = wireQuote k p := by
  refine le_antisymm (hf.le_offer hk ?_) ?_
  · exact ⟨[],[p],by simp,by simp [hp],by simp,by simp⟩
  · have rev : -wireQuote k p ∈ offers k (-p.pl⁺) :=
      ⟨[p],[],by simp [hp],by simp,by simp,by simp⟩
    have h := hf.neg.le_offer hk rev
    rw [hf.quote_neg hk] at h
    exact neg_le_neg_iff.mp h

/-- With no extra facets the reference is the positive part of the
difference between the tap and the row, evaluated at each point. -/
lemma two_facets (M : Mask) (r h : Pair) (y₀ : M.Y) (hr : ∀ y, M.row y = r)
    (hh : ∀ i, M.head i = h) (none : ∀ y, IsEmpty (M.J y)) :
    M.dummyProfile = (h-r).pl⁺ := by
  have heads : M.headProfile = h.pl := by
    simp only [Mask.headProfile,hh]
    exact finSup_const _
  have sides (y) : M.sideProfile y = r.pl := by
    refine le_antisymm (finSup_le ?_) ?_
    · rintro (_|j)
      · simp [hr]
      exact (none y).false j |>.elim
    simpa only [hr] using M.row_le y
  have profile : M.profile = h.pl ⊓ r.pl := by
    refine le_antisymm (le_inf (M.profile_le_head.trans_eq heads)
      ((M.profile_le_side y₀).trans_eq (sides y₀))) (le_finInf ?_)
    rintro (_|y)
    · exact inf_le_left.trans_eq heads.symm
    exact inf_le_right.trans_eq (sides y).symm
  ext P
  rw [Mask.dummyProfile_apply,heads,profile]
  simp only [sides,hr,show r.pl P = r P from rfl,sub_self,Finset.sum_const_zero,add_zero,PL.inf_apply]
  change h P - min (h P) (r P) = max ((h-r) P) 0
  rw [Pair.sub_apply]
  rcases le_total (h P) (r P) with le|le
  · rw [min_eq_left le,sub_self,max_eq_right (sub_nonpos.mpr le)]
  rw [min_eq_right le,max_eq_left (sub_nonneg.mpr le)]

end ExactAmounts
end
