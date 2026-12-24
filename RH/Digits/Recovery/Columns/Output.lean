import RH.Digits.Residues.Access.CopyAt
import RH.Bounds.PrimePowers.Readout.BinaryRows

/-! The output row has one variable. It obeys the same two bounds as
the rectangular system used in the cost of a binary update. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open RampBand
open scoped RealInnerProductSpace Classical
namespace UniformDigits.BinomialRead.Columns

theorem output_copy {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod 2))
    {I L : Type} [Finite L] [Nonempty L] [Finite I] (H : ℕ)
    {T : Bose (ZMod 2) L I} {x : I} {z : L → ZMod 2} {t : ℝ} (ht : 0 < t)
    (hr : T.row x = (outputMask H).row ())
    (hp : T.Taps (Signal.C z + Signal.var x) ((outputMask H).head ())) :
    J.toFamily.graded ((T.setLabel (T.label ⊔ View.copy outputSite z)).graded t) ≤
      J.toFamily.graded (T.graded t) + value G (1/t) := by
  let b := seed H/64
  have hb : 0 < b := by unfold b; linarith only [seed_pos H]
  have app : (outputMask H).Applied T (fun _ => x) (Signal.C z) := by
    refine ⟨fun _ => hr,?_⟩
    rintro (⟨⟩|⟨_,e⟩)
    · change T.Taps (Signal.C z - ∑ _ : Unit, Signal.var x) _
      rw [Fintype.sum_unique,CharTwo.sub_eq_add]
      exact hp
    exact Empty.elim e
  have fit : Fits 2 (outputMask H) outputSite b := by
    refine ⟨hb,fun _ => neg_nonpos.mpr hb.le,fun _ => hb.le,?_⟩
    intro P
    by_cases h : ⟪outputSite,P⟫ ≤ b
    · refine .inr ⟨h,fun _ => ?_⟩
      change _ ≤ ⟪(0:Plane),P⟫ + b
      rw [inner_zero_left,zero_add];exact h
    refine .inl ⟨(),?_⟩
    change _ ≤ ⟪(1/4:ℝ) • axis,P⟫ + (2:ℕ)* -b
    simp only [outputSite,real_inner_smul_left,Nat.cast_ofNat] at h ⊢
    linarith
  have : Nonempty (outputMask H).Y := ⟨()⟩
  rw [←grade_id,←grade_id]
  refine (fit.copy J app ht).trans (add_le_add le_rfl (value_le
    (div_le_div_of_nonneg_right ?_ ht.le)))
  have top : seed H ≤ 1 :=
    one_div_le_one_div_of_le one_pos (one_le_pow₀ (by norm_num)) |>.trans_eq (one_div_one)
  norm_num [b]
  linarith

end UniformDigits.BinomialRead.Columns
end
