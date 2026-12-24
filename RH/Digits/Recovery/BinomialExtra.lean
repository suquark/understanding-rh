module
public import RH.Digits.Recovery.BinomialSensor
public import RH.Geometry.Approximation.Cut

/-! Add a finite family of temporary taps on the old arithmetic rows.
Compare every retained mask inside the same augmented system. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical

namespace UniformDigits.BinomialRead

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
    {t : ℝ} (ht : 0 < t) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    (M : α → Mask) (x : α → L → 𝓞 ℚ)

include ht in
theorem translations {X : Type} [Finite X] (U : Bose ℚ L X)
    (z : α → Signal ℚ L X) (read : ∀ j, Translation U (M j) (z j)) :
    measured (coldReadout Z i t) U M z t ≤ U.reader t Z i := by
  let F := coldReadout Z i t (L:=L)
  have extra := family_upper F U M z (t:=t) (fun _ => 0) (by
    intro Y _ D e emb j
    rw [add_zero]
    exact Translation.reader Z i ((read j).rename emb) ht)
  rw [finsum_zero,add_zero] at extra
  exact (add_le_add_left extra (value (plus Z) (-bill M t))).trans_eq
    (by rw [add_assoc,←value_add,add_neg_cancel,value_zero,add_zero];rfl)

include ht in
theorem translated_family {X : Type} [Finite X] (U : Bose ℚ L X)
    (a : α → Signal ℚ L X) (N : β → Mask) (y : β → Signal ℚ L X)
    (read : ∀ j, Translation (U.masks N y) (M j) (Signal.rename Sum.inl (a j))) :
    measured (coldReadout Z i t) U M a t ≤ measured (coldReadout Z i t) U N y t := by
  let F := coldReadout Z i t (L:=L)
  have low : Lower F t := fun {_} _ R A z => lower Z i t ht R A z
  have step := (family_add F U M a N y low).trans
    (translations Z i ht M _ _ read)
  apply cancel_value (d:=bill N t)
  exact step.trans_eq (by
    rw [measured,add_assoc,←value_add,neg_add_cancel,value_zero,add_zero];rfl)

abbrev Slots := Empty ⊕ (Σ j, (S.masks j).Y)

/- The extra masks may involve any of the old variables. The desired
integer rows must depend only on labels so that we can add them first. -/
include ht in
theorem cost_with (N : β → Mask) (y : β → Signal ℚ L (Slots S)) (g : β → PL)
    (old : ∀ j, (original V S).Read (y j) (g j))
    (gap : ∀ j, (N j).profile 0 < g j 0)
    {c : ℝ} (toll : ∑ j, quote t ((N j).profile - g j)⁺ ≤ c)
    (read : ∀ j, Translation ((original V S).masks N y) (M j) (Signal.C (lift x j))) :
    Costs (plus Z) (rate (ints i) V M x t) (point i V S t) c := by
  let F := coldReadout Z i t (L:=L)
  let U := original V S
  let T := Bose.empty ℚ V
  let a := fun j => Signal.C (X:=Empty) (lift x j)
  let b := fun j => Signal.C (X:=Empty) (lift S.z j)
  have low : Lower F t := fun {_} _ R A z => lower Z i t ht R A z
  have high : Upper Z i t L := upper Z i t ht L
  have order := family_add F T M a S.masks b low
  have mid := translated_family Z i ht M U (fun j => Signal.C (lift x j)) N y (by
    intro j
    rw [Signal.rename_C]
    exact read j)
  simp only [a,Signal.rename_C] at order
  have up := Upper.family U N y Z i high g old gap
  rw [finsum_eq_sum_of_fintype] at up
  have chain := order.trans (mid.trans (up.trans (add_le_add_right (value_le toll) _)))
  change Costs (plus Z) (rate (ints i) V M x t) (rate (ints i) V S.masks S.z t) c
  rw [←toCosts,measured_eq,measured_eq]
  apply cancel_value (d:=bill S.masks t)
  rw [add_right_comm _ (value _ c)]
  conv_rhs =>
    lhs
    rw [measured,add_assoc,←value_add,
    neg_add_cancel,value_zero,add_zero]
  exact chain

end UniformDigits.BinomialRead
end
