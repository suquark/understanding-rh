module
public import RH.Coefficients.Local.KShift
public import RH.Coefficients.Local.KTap
public import RH.Coefficients.Phase.Separate
import all RH.Coefficients.Phase.Separate
import all RH.Coefficients.Phase.Paired
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    {R L X : Type} [CommRing R] [Finite L] [Finite X]

open PairedTranslation
variable [CharZero K] {p : ℕ} (D : LocalData R K p)
  (hi : ∀ i, v (D.φ i) ≤ 1) {T : Bose R L X} {A J B : Pair} {t : ℝ}

namespace LocalData
include hv hi
omit [CharZero K] in
lemma feed (ht : 0 < t) {z : Bool → Signal R L X} {w : BoseWeight K L (X ⊕ Bool)}
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).fire F D.φ t (BoseWeight.shift (fun i => Signal.map D.φ (z i)) w) ≤
      (T.paired A J B).fire F D.φ t w := by
  refine (Bose.fire_id F D.φ hv hi ht (restore hJ) _).trans
    (Bose.fire_positive F D.φ hv hi _ z ht ?_ h0 w)
  intro i
  apply (embeds ..).taps
  cases i
  · exact hA
  · exact hB

lemma lifted (w : BoseWeight K L X) (ht : 0 < t) (z : Bool → Signal R L X)
    (hz : ∀ i, (z i).Vanishes) (ha : T.Taps (z false) A)
    (hj : T.Taps (z false) J) (hb : T.Taps (z true) B)
    {q r : Signal R L (X ⊕ Bool)}
    (hq : q.Vanishes) (eq : Signal.shift z q = r) :
    (T.paired A J B).fire F D.φ t (BoseWeight.rename Sum.inl w * D.atom false r) =
      (T.paired A J B).fire F D.φ t (BoseWeight.rename Sum.inl w * D.atom false q) := by
  let W := BoseWeight.rename Sum.inl w * D.atom false q
  let Z := fun i => Signal.map D.φ (z i)
  have hz' := fun i => (hz i).map D.φ
  have eqW : BoseWeight.shift Z W = BoseWeight.rename Sum.inl w * D.atom false r := by
    unfold W Z
    rw [BoseWeight.shift_mul hz', BoseWeight.shift_rename hz', D.shift_phase hz hq, eq]
  rw [← eqW]
  have h := feed F hv D hi (w := W) ht ha hj hb hz
  have g := feed F hv D hi (z := -z) (w := BoseWeight.shift Z W) ht ha.neg hj.neg hb.neg
    (fun i => (hz i).neg)
  rw [show (fun i => Signal.map D.φ ((-z) i)) = -Z from by funext i; simp [Z],
    BoseWeight.shift_neg_shift hz'] at g
  exact h.antisymm g

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
