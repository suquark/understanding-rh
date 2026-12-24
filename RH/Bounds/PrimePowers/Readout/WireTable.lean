import RH.Digits.Recovery.Columns.Output
import RH.Digits.Recovery.Columns.Comparison
import RH.Digits.Recovery.BinomialMask
import RH.Bounds.Lower.DemandNil
import RH.Bounds.PrimePowers.Readout.BinaryRows

noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {I L : Type} [Fintype I] (row : I → Pair) (p : I → Plane)
    (a : I → ℝ) (h : ∀ i, -(a i) < (row i).b)
def wires (i : I) : Mask where
  Y := Unit
  I := Unit
  J _ := Empty
  row _ := row i
  head _ := ⟨p i,-a i⟩
  side _ j := j.elim
  head_lt _ _ := h i
  side_lt _ j := j.elim

variable {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod 2)) [Finite L]
    (V : View Plane L) (z : I → L → ZMod 2)

theorem price_eq (t : ℝ) :
    J.toFamily.graded ((table V row p a z).graded t) =
    J.toFamily.bose (RingHom.id (ZMod 2)) t (V.maskBose (wires row p a h) z) := by
  let F := J.toFamily.readout (RingHom.id (ZMod 2)) t (trivAV_ultra _) (L:=L)
  let M := wires row p a h
  let R := Empty ⊕ Σ i, (M i).Y
  let e : I ≃ R :=
    ⟨fun i => .inr ⟨i,()⟩, Sum.elim Empty.elim Sigma.fst, fun _ => rfl, by
      rintro (x|⟨i,u⟩)
      · exact x.elim
      · rfl⟩
  let g : I ≃ Empty ⊕ Σ i, (M i).Tap :=
    ⟨fun i => .inr ⟨i,.inl ()⟩, Sum.elim Empty.elim Sigma.fst, fun _ => rfl, by
      rintro (x|⟨i,u|⟨_,j⟩⟩)
      · exact x.elim
      · rfl
      · exact Empty.elim j⟩
  rw [← grade_id]
  refine F.equiv (table V row p a z) (V.maskBose M z) e g rfl (fun _ => rfl)
    (fun _ => rfl) ?_
  intro i
  change Signal.rename e (Signal.C (z i) + Signal.var i) =
      Signal.rename (Y:=R) Sum.inl (Signal.C (X:=Empty) (z i)) -
      ∑ y : Unit, Signal.var (L:=L) (R:=(ZMod 2)) (X:=R) (Sum.inr ⟨i,y⟩)
  rw [map_add,Signal.rename_C,Signal.rename_C,Signal.rename_var,Fintype.sum_unique]
  funext l
  rw [Pi.add_apply,Pi.sub_apply,CharTwo.sub_eq_add]
  rfl

theorem retained_cost [Nonempty L] {t : ℝ} (ht : 0 < t) :
    showRows G (fun (_ : Unit) => J.center V) +
       value G (∑ i, (wires row p a h i).dummy t) ≤
      J.toFamily.graded ((table V row p a z).graded t) := by
  rw [price_eq row p a h]
  have lo := J.under_masks (RingHom.id (ZMod 2)) V (wires row p a h) z ht
  rw [Paper.bill,finsum_eq_sum_of_fintype] at lo
  exact lo

end UniformDigits.BinomialRead.Columns
end
