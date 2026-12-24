import RH.Bounds.PrimePowers.Sensors.ProductFormula
import RH.Bounds.PrimePowers.Readout.BinaryIntervals
import RH.Bounds.PrimePowers.Sector.SectorLow

/-! Each input integer has a single index, regardless of its interval count.
A common shift of these rows changes their maximum by at most the shift.
Only the exponential allowance is charged to every individual row. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real Activation
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical InnerProductSpace

namespace UniformDigits.BinomialRead
/-- At half the common lower bound for the left endpoints the rising line
is nonpositive. The descending line is still nonnegative there. -/
theorem Intervals.validCut (A : Intervals) (k : A.Key) {s : ℝ}
    (hs : 0 < s) (lo : s ≤ A.l k) : (A.tent 0 k).ValidCut (s/2) := by
  have front : (A.tent 0 k).f (s/2) ≤ 0 := by
    rw [A.front,A.a_zero,Intervals.V]
    linarith only [mul_le_mul_of_nonneg_left lo A.hpos.le,
      mul_le_mul_of_nonneg_right A.steep hs.le, mul_pos A.pos hs]
  refine ⟨half_pos hs,front,front.trans ?_⟩
  rw [A.back,Intervals.U]
  linarith only [mul_le_mul_of_nonneg_left (lo.trans (A.width k).le) A.hpos.le,
    mul_pos A.pos hs,mul_pos A.hpos hs]

variable {ι L : Type} [Fintype ι] [Fintype L]
    {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K) (V : View Plane L)
    (A : ι → Intervals) (x : ι → L → ℤ)
    {b s U : ℝ}

theorem shared (hb : 0 ≤ b) (hs : 0 < s)
    (width : ∀ j l, WidthLE ((x j l : ℤ) : 𝓞 ℚ) b)
    (floor₀ : ∀ j, ∀ k : (A j).Key, s ≤ (A j).l k)
    (room : (Fintype.card ι : ℝ) * ((b + 3*b) / (s/2)) +
      4 * (Fintype.card (inputs A x).I * (exp (-(3*b)) / (s/2))) ≤ U) :
    Shared Z i V (inputs A x) U := by
  let S := inputs A x
  have cut (j : S.I) : (S.tent j).ValidCut (s/2) := by
    exact (A j.1).validCut j.2 hs (floor₀ _ _)
  refine ⟨fun _ => b, fun _ => 3*b, fun _ => s/2, fun _ => hb,
    fun _ => by positivity, fun j => width j.1, cut,
    fun j x _ => Tent.row_of_empty _ (inferInstance : IsEmpty Empty) x, ?_⟩
  intro T α hα t ht
  let p := α*(b+3*b)
  have hp : 0 ≤ p := by unfold p; positivity
  let N := S.lower fun _ => p
  refine (by_signal Z i V (S ++ T) (N ++ T)
    (Sum.elim (fun a l => (x a l : 𝓞 ℚ)) T.z)
    (Sum.elim (fun j => .inl j.1) Sum.inr) (by rintro (_|_) <;> rfl)
    (Sum.elim (fun j => (N.tent j).mask.profile) (fun j => (T.tent j).mask.profile))
    ?_ (Sum.elim (fun _ => p) (fun _ => 0)) (Sum.rec (fun _ => hp) (fun _ => le_rfl))
    (half_pos hs) ?_ ht).mono ?_
  · rintro (j|j)
    · exact Sensors.Has.read V ((N.has j).inl T)
    · exact Sensors.Has.read V ((T.has j).inr N)
  · rintro (j|j) X
    · change (S.tent j).W (X 0) ≤ max (((S.tent j).lower p).mask.profile X) 0 +
        if s/2 < X 0 then p else 0
      rw [Tent.mask_profile, Tent.W_lower, max_eq_left hp]
      split
      · exact sub_le_iff_le_add.mp (le_max_left ..)
      · rename_i h
        rw [add_zero]
        exact ((cut j).nonpos (le_of_not_gt h)).trans (le_max_right ..)
    · change (T.tent j).W (X 0) ≤ max ((T.tent j).mask.profile X) 0 +
        if s/2 < X 0 then 0 else 0
      simp only [Tent.mask_profile, ite_self, add_zero]
      exact le_max_left ..
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero]
    rw [show (Fintype.card ι : ℝ) * (p / (s/2)) =
      α * (Fintype.card ι * ((b+3*b)/(s/2))) by unfold p; ring]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr room) hα

end UniformDigits.BinomialRead
end
