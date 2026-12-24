import RH.Bounds.PrimePowers.Readout.BinomialTargets
import RH.Digits.Assembly.WholeLeft

/-! The right endpoint receives the pad residues at their original widths.
Together with all output bits they give the exact full view. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
namespace UniformDigits.BinomialRead.Rows
open BinaryCompute Whole
open BinaryAngles (Idx count)

variable (v : Params) (n : ℕ)

private lemma residue_label (d : Params) (s : Seed d n) (l : Fin n) :
    s.signal l % (2:ℤ)^d.e = ((s.2.1 l).val : ℤ) := by
  have hΓ : (d.Γ : ZMod (2^d.e)) = 0 := by
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    simpa only [OneParameters.Input.Q, d.binary] using d.Q_dvd
  have fact : (s.signal l : ZMod (2^d.e)) = s.2.1 l := by
    have h := congrFun s.mask_sum l
    simp only [Finset.sum_apply] at h
    simp only [Seed.signal, Seed.component, Seed.masked, Int.cast_sum, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, hΓ, zero_mul, zero_add, ZMod.natCast_zmod_val]
    exact h
  rw [← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_pow, ← ZMod.val_intCast, fact]

theorem full_eq (A : Idx v n → Intervals)
    (width : ∀ i, (A i).e = count v n i)
    (right : ∀ i, (A i).V • axis = BinaryView.rightSite v) :
    table v n ⊔ bits A n (v.m+v.a) (End.x v n) (y v n) = full v n := by
  have bound (r : Fin n) (a : Assign v n) : 0 ≤ y v n r a ∧ y v n r a < 2^(v.m+v.a) :=
    ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
  rw [targets A n _ _ _ bound, ← sup_assoc]
  apply View.ext
  intro s a b
  have pads :
      (View.join fun i => View.copy ((A i).V • axis)
        (fun l => End.x v n i l % 2^(A i).e)).rel s a b ↔
      ∀ j : BinaryCompute.Index v, s = BinaryView.rightSite (atPosition v j) →
        (proj v n j a).1.2.1 = (proj v n j b).1.2.1 := by
    simp only [right,width,End.x,View.rel_join,View.rel_copy,count,residue_label,Nat.cast_inj]
    constructor
    · intro h j hj
      funext r
      exact ZMod.val_injective _ (h (j,r) hj)
    · intro h i hi
      exact congrArg ZMod.val (congrFun (h i.1 hi) i.2)
  rw [View.rel_sup,View.rel_sup,pads]
  constructor
  · rintro ⟨⟨⟨blocks,quot⟩,pad⟩,last⟩
    refine ⟨⟨fun j => ?_,quot⟩,last⟩
    obtain ⟨⟨seed,records⟩,shares⟩ := blocks j
    exact ⟨⟨⟨seed,pad j⟩,records⟩,shares⟩
  · intro h
    exact ⟨⟨table_le_full v n h, fun j => (more_le v n j h).1.2⟩, h.2⟩

end UniformDigits.BinomialRead.Rows
end
