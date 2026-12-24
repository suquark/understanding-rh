module
public import RH.Coefficients.Phase.Basic
public import RH.Coefficients.Masks.Embedding
public import RH.Coefficients.Masks.Affine

/-! The two new rows are U (false) at the origin and Z (true) at
the decreasing line. The zero line makes the cost of the whole mask a reference cost. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
variable {R L X Y : Type} [CommRing R]

namespace Seed
variable {T : Bose R L X} {p : ℕ} (s : Seed T p)

abbrev mask (hp : 0 < p) : Mask where
  Y := Bool
  I := Unit
  J _ := Empty
  head _ := s.A.rescale p
  row b := if b then s.B.rescale p else 0
  side _ := Empty.elim
  head_lt _ b := by
    have h := Nat.cast_pos (α:=ℝ) |>.mpr hp
    have hn : s.A.b / p < (0:ℝ) := div_neg_of_neg_of_pos s.neg h
    cases b
    · exact hn
    · exact hn.trans (div_pos s.pos h)
  side_lt _ := fun j => j.elim

lemma mask_nonpos (hp : 0 < p) : (s.mask hp).profile ≤ 0 := by
  refine ((s.mask hp).profile_le_side false).trans (finSup_le ?_)
  rintro (_ | j)
  · exact Pair.pl_zero.le
  · exact Empty.elim j

lemma mask_neg (hp : 0 < p) : (s.mask hp).profile 0 < 0 := by
  rw [Mask.profile_zero]
  exact (s.mask hp).headProfile_lt false

lemma shift_nonpos (hp : 0 < p) {β : ℝ} (hb : 0 ≤ β) :
    ((s.mask hp).shift (-β)).profile ≤ 0 := by
  intro P
  rw [Mask.shift_profile_apply]
  exact add_nonpos (s.mask_nonpos hp P) (neg_nonpos.mpr hb)

lemma shift_neg (hp : 0 < p) {β : ℝ} (hb : 0 ≤ β) :
    ((s.mask hp).shift (-β)).profile 0 < 0 := by
  rw [Mask.shift_profile_apply]
  exact add_neg_of_neg_of_nonpos (s.mask_neg hp) (neg_nonpos.mpr hb)

end Seed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
