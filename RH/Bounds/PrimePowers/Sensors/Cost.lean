module
import all RH.Bounds.PrimePowers.Sensors.Sensor
import RH.Bounds.PrimePowers.Sensors.Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Real MvPolynomial
noncomputable section

/-- The factor left over after paying a tap. Both head and side taps
satisfy the same estimate. The individual radius h cancels. -/
lemma spare {R h x W : ℝ} (hr : 0 ≤ R) (maximum : R ≤ W)
    (hx : x ≤ exp h + exp (h+R)) :
    exp (-(2*W+4)) ≤ 1 - x * exp (-(h+R+exp (-R))) := by
  let u := exp (-R)
  have up : 0 < u := exp_pos _
  have small : u ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have square : 1 + u + u^2/4 ≤ exp u := by
    calc
      _ = (u/2+1) * (u/2+1) := by ring
      _ ≤ exp (u/2) * exp (u/2) :=
        mul_self_le_mul_self (by positivity) (Real.add_one_le_exp _)
      _ = _ := by rw [← exp_add, add_halves]
  have reach : 4 * exp (-(2*W+4)) ≤ u^2 * exp (-u) := by
    calc
      _ ≤ exp 3 * exp (-(2*W+4)) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 3]) (exp_pos _).le
      _ ≤ (exp (-R) * exp (-R)) * exp (-u) := by
        simp only [← exp_add]
        rw [exp_le_exp]
        linarith only [small, maximum]
      _ = _ := by rw [sq]
  have fac : x * exp (-(h+R+exp (-R))) ≤ (1+u) * exp (-u) := by
    calc
      _ ≤ (exp h + exp (h+R)) * exp (-(h+R+u)) :=
        mul_le_mul_of_nonneg_right hx (exp_pos _).le
      _ = (exp (-R)+1) * exp (-u) := by
        rw [add_mul, add_mul, one_mul, ← exp_add, ← exp_add, ← exp_add]
        ring_nf
      _ = _ := by rw [add_comm _ 1]
  have key := mul_le_mul_of_nonneg_right square (exp_pos (-u)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at key
  linarith only [key, fac, reach]

private theorem affine {K X : Type} [Field K] (v : InfinitePlace K) (a : X → ℝ)
    (x : X) (h R : ℝ) (hx : a x = h + R) (z : 𝓞 K) (hz : v z ≤ exp h) :
    l1 (normIntegral v) (radius ∘ a) (C z - MvPolynomial.X x) ≤
      exp h + exp (h + R) := by
  refine le_trans (map_sub_le_add _ _ _) ?_
  rw [l1_C, l1_X, map_one, one_mul]
  change v z + exp (a x) ≤ _
  rw [hx]
  exact add_le_add hz le_rfl

variable {K L : Type} [Field K] (S : Sensors (𝓞 K) L)
    (V : View Plane L) (h R : S.I → ℝ)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i))
    (hr : ∀ i, 0 ≤ R i) {W : ℝ} (upper : ∀ i, R i ≤ W)
include hz hr upper

private lemma tap_spare (v : InfinitePlace K) (j : Taps S) (l : L) :
    exp (-(2*W+4)) ≤ 1 - l1 (normIntegral v) (radius ∘ rowBudget S h R)
      ((S.bose V).tap j l) * exp (-tapBudget S h R W j) := by
  rcases j with j | ⟨i, f | ⟨y, g⟩⟩
  · exact j.elim
  · let row (y : (S.masks i).Y) : Rows S := .inr ⟨i, y⟩
    apply spare (h := h i) (hr i) (upper i)
    change l1 (normIntegral v) (radius ∘ rowBudget S h R)
      ((Signal.rename (Sum.inl : Empty → Rows S) (Signal.C (S.z i)) -
        ∑ y, Signal.var (L := L) (R := 𝓞 K) (row y)) l) ≤ _
    rw [Signal.rename_C, Fintype.sum_unique]
    exact affine v _ (row default) _ _ rfl _ (hz i l v)
  · have hw := (hr i).trans (upper i)
    change exp _ ≤ 1 - l1 (normIntegral v) (radius ∘ rowBudget S h R)
      (X (Sum.inr ⟨i, y⟩)) * exp (-(h i + R i + exp (-W)))
    rw [l1_X, map_one, one_mul]
    change exp _ ≤ 1 - exp (h i + R i) * _
    generalize h i + R i = u
    have e := spare (h:=u-W) hw le_rfl
      (show exp u ≤ exp (u-W) + exp ((u-W)+W) by
        rw [sub_add_cancel]; exact le_add_of_nonneg_left (exp_pos _).le)
    rwa [sub_add_cancel] at e

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
