module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Transfer.Cuts
public import RH.Coefficients.Masks.Read
public import RH.Geometry.Approximation.Ridge

/-! A single row for a cut. Choosing the slope before the price
makes the cost bound uniform in the scale of the estimate. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace Cut

variable (d : Cut) {G n : ℝ}

/-- The variable Y represents the upper half, and x−Y the lower half. -/
def mask (hg : 0 < G) (hn : 0 < n) : Mask where
  Y := Unit
  I := Unit
  J _ := Unit
  head _ := ⟨n • d.u,G-n*d.b⟩
  row _ := ⟨-(n • d.u),G+n*d.b⟩
  side _ _ := 0
  head_lt _ _ := (sub_lt_self _ (mul_pos hn d.pos)).trans (lt_add_of_pos_right _ (mul_pos hn d.pos))
  side_lt _ _ := add_pos hg (mul_pos hn d.pos)

theorem bound (hg : 0 < G) (hn : 0 < n) :
    (d.mask hg hn).profile⁺ ≤ ridge d.u d.b (G/n) n := by
  intro z
  rw [ridge_eval _ _ (div_pos hg hn) hn,mul_div_cancel₀ _ hn.ne']
  refine max_le ?_ (le_max_right ..)
  rcases le_total ⟪d.u,z⟫ d.b with h|h
  · apply ((d.mask hg hn).profile_le_head z).trans
    rw [Mask.headProfile,PL.finSup_apply,abs_of_nonpos (sub_nonpos.mpr h)]
    apply finSup_le
    intro i
    apply le_max_of_le_left
    change (Pair.mk (n • d.u) (G-n*d.b)) z ≤ _
    rw [Pair.mk_apply,real_inner_smul_left]
    exact le_of_eq (by ring)
  · have side (M : Mask) (y : M.Y) (c : ℝ) (hc : ∀ j, M.sideFacet y j z ≤ c) :
        M.profile z ≤ c := by
      apply (M.profile_le_side y z).trans
      rw [Mask.sideProfile,PL.finSup_apply]
      exact finSup_le hc
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply side (d.mask hg hn) ()
    rintro (_|i)
    · apply le_max_of_le_left
      change (Pair.mk (-(n • d.u)) (G+n*d.b)) z ≤ _
      rw [Pair.mk_apply,inner_neg_left,real_inner_smul_left]
      exact le_of_eq (by ring)
    · change (0 : Pair) z ≤ _
      simp

theorem priced (hg : 0 < G) {ε : ℝ} (hp : 0 < ε) :
    ∃ (n : ℝ) (hn : 0 < n), (d.mask hg hn).profile 0 < 0 ∧
      ∀ t, 0 < t → quote t (d.mask hg hn).profile⁺ ≤ ε := by
  let K := 4*G*‖d.u‖/d.b^2
  have hb := d.pos
  obtain ⟨n,h⟩ := exists_nat_gt (max (2*G/d.b) (K*G/ε))
  have hl := (div_lt_iff₀ hb).mp ((le_max_left ..).trans_lt h)
  have hn : 0 < (n : ℝ) := lt_trans (by positivity : 0 < 2*G/d.b) ((le_max_left ..).trans_lt h)
  refine ⟨n,hn,?_,fun t ht => ?_⟩
  · apply lt_of_le_of_lt ((d.mask hg hn).profile_le_head 0)
    rw [Mask.headProfile,PL.finSup_apply,finSup_lt_iff]
    intro i
    change (Pair.mk ((n : ℝ) • d.u) (G-n*d.b)) 0 < 0
    simpa using sub_neg.mpr (show G < n*d.b by linarith)
  have hr : 2*(G/n) ≤ d.b := by
    rw [← mul_div_assoc,div_le_iff₀' hn]
    exact hl.le
  have hε : K * (G/n) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀' hn]
    exact ((div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt h)).le
  exact ((paid_ridge d.u ht (div_pos hg hn) hn hr (mul_div_cancel₀ G hn.ne')).mono
    (d.bound hg hn) hε).bound hp.le

end Cut
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
