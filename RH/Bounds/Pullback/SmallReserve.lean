module
public import RH.Bounds.PrimePowers.Readout.SmallInputs
public import RH.Bounds.Pullback.PullRange

/-! Reserve the exact size of the short catalyst interval. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation.Extraction DigitLabels NumberField
namespace ExactPrice.Pullback
open SmallBox

def smallReserve (q m a : ℕ) (c : ℚ) : Formula :=
  fixed ((Estimate.fixed ((Amount.ofNat (countZ q m a)).scale (1/100))).sub
    (Estimate.rational c))

theorem smallReserve_eq {L : Type} {n : ℕ} (ids : Labels L) (z : Fin n → L → 𝓞 ℚ)
    (Q : DigitPrime ℚ) {p : ℕ} [Fact p.Prime] (ρ : 𝓞 ℚ →+* ZMod p)
    {m : ℕ} (hq : 8 ≤ Real.log Q.q) (hs : 5 ≤ m) (hm : Q.q ^ (5*m) ≤ p)
    (hw : ∀ i e, WidthLE (z i e) (2*m*Q.c))
    (l : Labels ↥(make ids z Q.q m hs).Z) (c : ℚ) :
    reserve p (List.map (fun x : (make ids z Q.q m hs).Z => x.val.val.num) l.all) c =
      smallReserve Q.q m (magnitude ids z) c := by
  let b := make ids z Q.q m hs
  let v : b.Z → 𝓞 ℚ := Subtype.val
  have hz : Function.Injective (fun y : b.Z => ρ (v y)) :=
    (SmallBox.priced Q hq hs (maximum_le ids z Q hw)).1 _ hm ρ
  have size : b.Z.card = countZ Q.q m (magnitude ids z) :=
    (sizes Q.q m (magnitude ids z) (by omega)).2.2.1
  have entries := counts p l v ρ
  rw [← Nat.card_congr (Equiv.ofInjective _ hz),Nat.card_eq_fintype_card,Fintype.card_coe,size] at entries
  change reserve p (List.map (fun x : b.Z => (v x).val.num) l.all) c = _
  rw [reserve,entries,smallReserve]

end ExactPrice.Pullback
end
