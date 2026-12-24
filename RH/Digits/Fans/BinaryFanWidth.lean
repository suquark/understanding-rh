import RH.Digits.Fans.BinaryChoiceGrid
import RH.Digits.Fans.BinaryOmittedWidth

/-! The three unused open sectors lie outside the two selected slope
intervals. The support of every one of their cells already reaches the
horizontal endpoint in the interior of those intervals. -/
noncomputable section
namespace UniformDigits.BinaryChoice
open BinaryCompute BinarySquare
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell axis axis_inner norm_axis)
open scoped Classical RealInnerProductSpace

variable (v : Params)

private theorem excluded {i : Rank v} (hi : omitted v i) (p : Point)
    (hp : 0 < p.1) (gap : (1/(v.B:ℝ)^200)*p.1 < |p.2|)
    (tails : |p.2| < (v.B:ℝ)^121*p.1) : ¬ region v i p := by
  intro inside
  have gp : 0 < (1/(v.B:ℝ)^200)*p.1 := by
    have := Nat.cast_pos (α:=ℝ) |>.mpr (B_pos v)
    positivity
  rcases (omitted_iff v i).mp hi with low|mid|high
  · have bad := (side (Nat.zero_le _) inside hp).1 (by omega)
    rw [mark_start] at bad
    linarith only [bad,gp,(abs_lt.mp tails).1]
  · have l := (side (nx_le v.B (B_pos v)) inside hp).2 (by omega)
    have r := (side (show nx v.B + 1 ≤ bins v.B by unfold bins; omega)
      inside hp).1 (by omega)
    rw [mark_left,neg_mul] at l
    rw [mark_right] at r
    exact gap.not_ge (abs_le.mpr ⟨l.le,r.le⟩)
  · have bad := (side (le_refl (bins v.B)) inside hp).2 (by omega)
    rw [mark_end] at bad
    linarith only [bad,gp,(abs_lt.mp tails).2]

private theorem covered (S : Finset Plane) {i : Rank v} (P : Plane)
    (off : ¬ region v i (P 0,P 1)) : P 0 ≤ (cell v S i).support P := by
  have safe := external v S i (P 0,P 1) off
  have eq : vec (P 0,P 1) = P := by ext k; fin_cases k <;> rfl
  rw [eq] at safe
  have hz : 1 ≤ (layout v).layout.Z := by
    rw [←strength_cast]
    exact_mod_cast (show 1 ≤ strength v from strength_pos v)
  have hn := real_inner_le_norm axis P
  rw [axis_inner,norm_axis,one_mul] at hn
  exact hn.trans ((le_mul_of_one_le_left (norm_nonneg _) hz).trans safe)

/-- Each direction lies in at most one of the open sectors. This saves
the full factor equal to the number of sectors in the width estimate. -/
theorem omitted_sum (S : Finset Plane) :
    (∑ i : {i : Rank v // omitted v i},
      ((cell v S i.val ⊔ Cell.seg axis).width - (cell v S i.val).width)) ≤
      1/(v.B:ℝ)^200 + 1/((v.B:ℝ)^121)^2 := by
  have : 0 < (v.B:ℝ) := Nat.cast_pos.mpr (B_pos v)
  refine Omitted.joint (by positivity) (by positivity) Finset.univ
    (fun i : {i : Rank v // omitted v i} => cell v S i.val) ?_ ?_
  · intro i _ P hp gap tails
    exact covered v S P (excluded v i.property (P 0,P 1) hp gap tails)
  intro i _ j _ ne P
  by_cases inside : region v i.val (P 0,P 1)
  · exact Or.inr (covered v S P (fun hj => ne (Subtype.ext (exclusive inside hj))))
  exact Or.inl (covered v S P inside)

theorem omitted_two (S : Finset Plane) :
    (∑ i : Bool × {i : Rank v // omitted v i},
      ((cell v S i.2.val ⊔ Cell.seg axis).width - (cell v S i.2.val).width)) ≤
      2 * (1/(v.B:ℝ)^200 + 1/((v.B:ℝ)^121)^2) := by
  rw [Fintype.sum_prod_type]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    using mul_le_mul_of_nonneg_left (omitted_sum v S) (by norm_num : (0:ℝ) ≤ 2)

end UniformDigits.BinaryChoice
