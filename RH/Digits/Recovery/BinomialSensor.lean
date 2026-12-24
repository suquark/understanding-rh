-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Digits.Recovery.BinomialPrice
public import RH.Bounds.PrimePowers.Readout.Read

/-! Use any one old increasing head and the coefficient row of that
sensor. Neither a symmetric interval nor a unique head is required. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical

namespace UniformDigits.BinomialRead

variable {L : Type} (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

abbrev original := V.maskBose S.masks (lift S.z)
abbrev varAt (j : S.I) : Signal ℚ L (Empty ⊕ (Σ i, (S.masks i).Y)) :=
  Signal.var (Sum.inr ⟨j,()⟩)

lemma from_sensor (j : S.I) (a : (S.tent j).I) (z : L → ℤ)
    (eq : S.z j = fun l => (z l : 𝓞 ℚ)) :
    (original V S).Taps (intSig z - varAt S j) ((S.tent j).head a).pair ∧
    (original V S).Taps (varAt S j) (S.tent j).row.pair := by
  have ap := V.applied_maskBose S.masks (lift S.z) j
  have h := ap.head a
  have e : lift S.z j = fun l => (z l:ℚ) := by
    ext l
    simp [lift,eq]
  let : Unique (S.masks j).Y := inferInstanceAs (Unique Unit)
  rw [Mask.share_none,Fintype.sum_unique,e] at h
  refine ⟨?_,?_⟩
  · exact h
  · exact Taps.row (T:=original V S) (Sum.inr ⟨j,()⟩)

theorem of_sensor [Finite L] (j : S.I) (a : (S.tent j).I) (z : L → ℤ) (k : ℕ)
    (eq : S.z j = fun l => (z l : 𝓞 ℚ))
    (loc : V.center.Holds (S.tent j).row.pair.site z)
    (hb : 0 ≤ (S.tent j).row.b) (M : Mask)
    (fit : FitsWire M (scaled ((S.tent j).head a).pair k) (S.tent j).row.pair) :
    Translation (original V S) M (intSig (fun l => Ring.choose (z l) k)) := by
  obtain ⟨h,r⟩ := from_sensor V S j a z eq
  rw [sub_eq_add_neg] at h
  exact read_mask z k h r.neg loc ((S.tent j).head_neg a).le hb M fit

end UniformDigits.BinomialRead
end
