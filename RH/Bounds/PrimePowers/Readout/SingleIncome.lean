import RH.Bounds.PrimePowers.Readout.BinaryIncome
import RH.Bounds.PrimePowers.Readout.SingleShared
import RH.Bounds.PrimePowers.Balance.SectorCenter
import RH.Digits.Comparison.BinaryFanPaidBudget

/-! Each original row uses two generating indices. The credit computed
at t equals the change of diagonal prices at that same scale. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Activation Unified.Observation
open Bose Bose.Paper Panel
open scoped Classical

namespace UniformDigits.BinomialRead
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

theorem initial {L ι : Type} [Fintype L] [Nonempty L] [Fintype ι]
    (V : View Plane L) (A : ι → Intervals) (x : ι → L → ℤ) {t : ℝ} (ht : 0 < t) :
    Costs (plus Z) (point i V (inputs A x) t)
      (fun (_:Unit) u => u.H (centerRaw K V).obj)
      ((∑ j, (A j).price) - (∑ j, (A j).gap t) + (∑ j, (A j).excess)) := by
  let S := inputs A x
  let T := Bose.empty (𝓞 ℚ) V
  let F := coldReadout Z (ints i) t (L:=L)
  let fee (j : S.I) := (A j.1).fee t j.2
  have step : Costs (plus Z) (point i V S t) (point i V Sensors.empty t) (∑ j : S.I, fee j) := by
    rw [←Panel.toCosts,←price_eq Z i V S,←price_eq Z i V Sensors.empty]
    have gen := family_upper F T S.masks (fun j => Signal.C (S.z j)) (t:=t) fee (by
      intro Y _ U f _ j
      rw [Signal.rename_C]
      let M := (A j.1).tent 0 j.2
      have h : SingleWire M.mask (M.head ()).pair M.row.pair :=
        ⟨⟨inferInstanceAs (Unique Unit)⟩,fun _ => rfl,fun _ => rfl,fun _ => inferInstanceAs (IsEmpty Empty)⟩
      exact (generate Z (ints i) U h (M.head_neg ()) (mul_pos (A j.1).hpos ((A j.1).right j.2))
        (S.z j) ht).trans (add_le_add_right (value_le ((A j.1).single ht j.2)) _))
    have hi := add_le_add_left gen (Panel.value (plus Z) (-Bose.Paper.bill S.masks t))
    rw [add_assoc,←value_add,add_right_comm _ _ (-_),add_neg_cancel,zero_add,finsum_eq_sum_of_fintype] at hi
    have : IsEmpty (Sensors.empty (R:=𝓞 ℚ) (L:=L)).I := inferInstanceAs (IsEmpty Empty)
    simp only [measured,Readout.nil,Bose.Paper.bill,finsum_of_isEmpty,neg_zero,value_zero,add_zero]
    exact hi
  refine (step.trans (no_sensors Z i V t)).mono ?_
  rw [add_zero,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  change (∑ j : Σ i, (A i).Key, (A j.1).fee t j.2) ≤ _
  rw [Fintype.sum_sigma]
  exact (Finset.sum_congr rfl fun j _ => (A j).cost t).le

end UniformDigits.BinomialRead

namespace UniformDigits.Whole.End.Single
open BinaryCompute BinomialRead
open BinaryAngles (Idx)

variable (v : Params) (n : ℕ) {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

theorem charge :
    (∑ i : Idx v n, (plan v n reg i).price) =
      ∑ j : Index v, BinaryFanPaid.budget (atPosition v j) n := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Intervals.price, plan, Intervals.V, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, BinaryFanPaid.budget]
  rw [show (atPosition v j).m = v.m from rfl]
  ring

theorem excess (hc : outer.card ≤ v.m^3) :
    ∑ i : Idx v n, (plan v n reg i).excess ≤ n / 2 := by
  have count : ∑ i : Idx v n, ((plan v n reg i).B.card:ℝ) ≤ n * (v.m:ℝ)^5 := by
    have c := row_count v n reg hc
    rw [interval_count] at c
    exact_mod_cast c
  have hm : 32 ≤ (v.m:ℝ) :=
    (BinarySensorDepth.base_lower v).trans (by exact_mod_cast v.b_le_m)
  have hp : 0 < (v.m:ℝ) := by linarith
  let f := 2*(32*(v.m:ℝ))^2/(v.m:ℝ)^10
  change (∑ i : Idx v n, ((plan v n reg i).B.card:ℝ)*f) ≤ _
  rw [←Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right count (show 0 ≤ f by unfold f;positivity)).trans ?_
  rw [mul_assoc]
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hm 3
  unfold f
  field_simp
  linarith only [h]

end UniformDigits.Whole.End.Single
end
