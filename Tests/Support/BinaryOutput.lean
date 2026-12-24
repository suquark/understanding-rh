import RH.Bounds.PrimePowers.Readout.BinaryRows

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open RampBand
open scoped RealInnerProductSpace
namespace UniformDigits.BinomialRead

lemma outputMask_apply (H : ℕ) (P : Plane) :
    (outputMask H).profile P = min (1/4*P 0 - seed H/64) (seed H/64) := by
  apply eq_of_forall_le_iff
  intro r
  rw [Mask.profile, PL.finInf_apply,le_finInf_iff]
  change (∀ i : Option Unit, _) ↔ _
  have h : (outputMask H).headProfile =
      (⟨(1/4:ℝ) • axis,-(seed H/64)⟩:Pair).pl := finSup_const (ι:=(outputMask H).I) (⟨(1/4:ℝ) • axis,-(seed H/64)⟩:Pair).pl
  have s (y) : (outputMask H).sideProfile y = (⟨0,seed H/64⟩:Pair).pl :=
    le_antisymm (finSup_le (by rintro (_|j); exact le_rfl;exact Empty.elim j))
      ((outputMask H).row_le y)
  rw [Option.forall]
  change (r ≤ (outputMask H).headProfile P ∧ ∀ y, r ≤ (outputMask H).sideProfile y P) ↔ _
  have : Nonempty (outputMask H).Y := ⟨()⟩
  simp [s,h,Pair.apply_def,real_inner_smul_left,sub_eq_add_neg]

end UniformDigits.BinomialRead
end
