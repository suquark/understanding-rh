import RH.Bounds.PrimePowers.Readout.RowStep
import RH.Bounds.PrimePowers.Readout.BinaryIncome
import RH.Bounds.PrimePowers.Readout.TwoFacets

noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open RampBand
open scoped Classical
namespace UniformDigits.BinomialRead

namespace Intervals
open Real
variable (A : Intervals)
theorem last (i : A.Key) : A.R i ≤ A.a A.e i := by
  by_cases he : A.e = 1
  · have h := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun k => log (A.R k)-log (A.l k))
      (fun k _ => sub_nonneg.mpr (Real.log_le_log (A.left k) (A.width k).le))
      (Finset.mem_univ i)
    rw [A.lengths,he,Nat.cast_one,one_mul,sub_le_iff_le_add,
      ←log_mul (by norm_num : (2:ℝ) ≠ 0) (A.left i).ne'] at h
    rw [a,he,pow_one]
    exact (log_le_log_iff (A.right i) (mul_pos two_pos (A.left i))).mp h
  exact (A.joined he i).le

def ref (t : ℝ) (i : A.Key) (j : ℕ) : ℝ :=
  Wire.wire t (2*A.h) (min (A.backCost i) (A.power j i) + A.backCost i)

theorem balance (t : ℝ) (i : A.Key) :
    A.ref t i 0 - A.ref t i A.e = A.credit t i := by
  have h₀ : A.power 0 i < A.backCost i :=
    A.power_lt ⟨0,A.ne⟩ i
  have hn : A.backCost i ≤ A.power A.e i :=
    mul_le_mul_of_nonneg_left (A.last i) A.hpos.le
  rw [ref,ref,min_eq_right h₀.le,min_eq_left hn,credit, power, a_zero,backCost]
  congr 1
  rw [Wire.kept,Wire.wire,
    show A.h*A.R i + A.h*A.R i = (2*A.h)*A.R i by ring,
    mul_div_cancel_left₀ _ (mul_pos two_pos A.hpos).ne']

theorem change (t : ℝ) (i : A.Key) :
    (∑ j : Fin A.e, (A.ref t i j.val - A.ref t i (j.val+1))) = A.credit t i := by
  rw [←Finset.sum_range (f:=fun j => A.ref t i j - A.ref t i (j+1)),←A.balance]
  exact Finset.sum_range_sub' _ _

end Intervals

namespace Columns
theorem reference {I : Type} (row : I → Pair) (p : I → Plane)
    (a : I → ℝ) (h : ∀ i, -(a i) < (row i).b) (i : I) {t : ℝ} (ht : 0<t)
    {d : ℝ} (hd : 0<d) (span : p i - (row i).site = d • axis) :
    (wires row p a h i).dummy t = Wire.wire t d (a i + (row i).b) := by
  let M := wires row p a h i
  let P := (⟨p i,-a i⟩:Pair) - row i
  have eq : M.dummyProfile = P.pl⁺ :=
    ExactAmounts.two_facets M (row i) ⟨p i,-a i⟩ () (fun _ => rfl) (fun _ => rfl)
      (fun _ => (inferInstance : IsEmpty Empty))
  have hh : P.b < 0 := sub_neg.mpr (h i)
  have hx : P = Intervals.wedge d (a i + (row i).b) := by
    exact Pair.ext span (show -a i - (row i).b = -(a i + (row i).b) by ring)
  have hf := M.flat_dummyProfile
  rw [eq] at hf
  change quote t M.dummyProfile = _
  rw [eq,ExactAmounts.single ht hh hf,hx,Intervals.price_wedge hd]
end Columns

namespace Rows
variable {ι : Type} [Fintype ι] (A : ι → Intervals) (n w H : ℕ)
omit [Fintype ι] in
private theorem aux_diff {t : ℝ} (ht : 0<t)
    (i : ι) (j : Fin (A i).e) (k : (A i).Key) :
    let d : Index A n w := ⟨.inl ⟨i,j⟩,k⟩
    (mask A n w H d).dummy t - (reserve A n w H d).dummy t =
      (A i).ref t k j.val - (A i).ref t k (j.val+1) := by
  intro d
  have hs : dest A n w H d - (row A n w H d).site = (2*(A i).h) • axis := by
    change (A i).V • axis - (A i).U • axis = _
    rw [← sub_smul]
    congr 1
    unfold Intervals.V Intervals.U;ring
  have hd := mul_pos two_pos (A i).hpos
  rw [old_eq,reserve,Columns.reference _ _ _ _ _ ht hd hs,
    Columns.reference _ _ _ _ _ ht hd hs,Intervals.ref,Intervals.ref,
    min_eq_right ((A i).power_lt j k).le]
  have he : (A i).power (j.val+1) k = 2*(A i).power j.val k := by
    unfold Intervals.power Intervals.a;rw [pow_succ];ring
  rw [he]
  rfl

theorem total_diff {t : ℝ} (ht : 0<t) :
    (∑ d, (mask A n w H d).dummy t) - (∑ d, (reserve A n w H d).dummy t) =
      ∑ i, (A i).gap t := by
  rw [←Finset.sum_sub_distrib,Fintype.sum_sigma,Fintype.sum_sum_type]
  have out (u : Fin n × Fin w) (k : Keys A n w (.inr u)) :
      (mask A n w H ⟨.inr u,k⟩).dummy t - (reserve A n w H ⟨.inr u,k⟩).dummy t = 0 :=
    sub_eq_zero.mpr rfl
  simp only [out,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Fin (A i).e, ∑ k : (A i).Key,
    ((mask A n w H ⟨.inl ⟨i,j⟩,k⟩).dummy t -
      (reserve A n w H ⟨.inl ⟨i,j⟩,k⟩).dummy t)) = _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => (Finset.sum_congr rfl fun j _ =>
    aux_diff A n w H ht i j k).trans ((A i).change t k))

end Rows
end UniformDigits.BinomialRead
end
