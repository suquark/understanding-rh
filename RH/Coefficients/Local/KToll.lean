module
public import RH.Coefficients.Local.KWire
import all RH.Coefficients.Exchange.Paired
import RH.Coefficients.Masks.ProofModel
import RH.Coefficients.Bose.Universal
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    {R L X : Type} [CommRing R] [Finite L] [Finite X]

namespace LocalData.PanelPair
open Bose
variable {P H : AbsoluteValue K ℝ} {p : ℕ} [Fact p.Prime]
  {t : ℝ} {D : LocalData R K p} [CharZero K]
  (hot : Family G P (id : Plane → Plane)) (cold : Family G H (id : Plane → Plane))
  (ha : D.Scalar t P H) (hc : IsNonarchimedean H) (hi : ∀ i, H (D.φ i) ≤ 1)

variable (T : Bose R L X) {A J B : Pair} (w : BoseWeight K L X)
omit [CharZero K] in
lemma from_read {Y : Type} [Finite Y] (j : R →+* K) (t : ℝ)
    (T : Bose R L Y) (w : BoseWeight K L Y) :
    (F.readout j t hv).run T w = T.fire F j t w := rfl

include ha hc hi in
lemma upper_dummy (hj : J.site = B.site) (hz : J.b ≤ -B.b) (hB : -B.b < A.b) :
    (T.paired A J (Score.shift (D.fraction t * D.allowance) B)).fire cold D.φ t (D.pairedWeight w) ≤
      T.fire cold D.φ t w + value G (toll A B.dual t) := by
  have he := mask_high cold hc D.φ hi T ha.pos w (a:=B.dual) hj hz hB
  have inv := Bose.Paper.exchange_return cold hc (t:=t) D (firstRow T A J)
    B.dual noRows (Score.shift (D.fraction t * D.allowance) B) noRows negU (BoseWeight.rename Sum.inl w) rfl
    (fun y => Empty.elim y)
    (fun k => by simpa [Pair.dual,←add_assoc] using ha.reduced_coeff k)
    (fun y => Empty.elim y)
  rw [from_read,from_read,exact_pair cold hc D.φ hi T ha.pos] at inv
  exact inv.trans he

include ha in
lemma lower_dummy (hB : -B.b < A.b) :
    T.fire hot D.φ t w + value G (toll A B.dual t) ≤
      (T.paired A J (Score.shift D.allowance B)).fire hot D.φ t (D.pairedWeight w) +
        value G (D.unitCost t + ‖B.site-A.site‖*D.unitCost t/(A.b+B.b)) := by
  let c := A.b+B.b
  let r := ‖B.site-A.site‖
  have hC : 0 < c := by unfold c; linarith only [hB]
  have hr : 0 ≤ r := norm_nonneg _
  let h := D.unitCost t
  have hh : 0 < h := D.unitCost_pos ha.pos
  let a : Pair := ⟨B.site,-B.b-h⟩
  have ha' : a.b < A.b := (sub_lt_self _ hh).trans hB
  have hq : toll A B.dual t ≤ toll A a t + r*h/c := by
    have hx := wire_loss ha.pos hr hC hh
    rw [show -c = -B.b-A.b by unfold c;ring,
      show -(c+h) = -B.b-h-A.b by unfold c;ring] at hx
    exact hx
  have hx := Bose.Paper.exchange_perturbed hot ha
    (show D.unitCost t / 2 ≤ h by unfold h; linarith) (firstRow T A J) B.dual noRows 0 negU
      (BoseWeight.rename Sum.inl w)
  rw [loweredDual_zero, Pair.dual_dual, owe_zero, one_mul, from_read,from_read,
    exact_pair hot ha.ultra D.φ ha.integral T ha.pos] at hx
  refine le_trans (add_le_add_right (Panel.value_le (G:=G) hq) _) ?_
  rw [Panel.value_add,←add_assoc,Panel.value_add,←add_assoc]
  exact add_le_add_left ((mask_low hot ha.ultra D.φ ha.integral T ha.pos w J ha').trans hx) _

end LocalData.PanelPair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
