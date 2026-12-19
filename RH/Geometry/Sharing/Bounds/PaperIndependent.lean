module
public import RH.Geometry.Sharing.Bounds.PaperBoseEquiv
public import RH.Geometry.Sharing.Lanes.PaperMaskDecode
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
variable {K : Subfield ℂ} [NumberField K] {L α : Type} [Finite L] [Fintype α]
  (Z : Kit K) (j : 𝓞 ℚ →+* K) (t : ℝ) (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ)
open Panel
variable {L' β : Type} [Finite L'] [Fintype β]
    (W : View Plane L') (N : β → Mask) (y : β → L' → 𝓞 ℚ)
attribute [local implicit_reducible] Bose.empty Bose.prod Bose.masks Bose.addRows Bose.addTaps

def measured := showRows (plus Z) (rate j V M x t)

theorem measured_eq :
    measured Z j t V M x = (V.maskBose M x).reader t Z j +
      value (plus Z) (-(∑ i, (M i).dummy t)) := by
  rw [measured,Bose.reader,Graded.reader,add_value]
  unfold rate Graded.reading data
  simp only [sub_eq_add_neg]

private def divide (F : Mask → Type) :
    Empty ⊕ (Σ i, F (Sum.elim M N i)) ≃ (Empty ⊕ (Σ i, F (M i))) ⊕ (Empty ⊕ (Σ i, F (N i))) :=
  (Equiv.emptySum _ _).trans ((Equiv.sumSigmaDistrib _).trans
    (Equiv.sumCongr (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm))

omit [Finite L] [Finite L'] in
private theorem tensor_tap {X Y F : Type} (m : Mask)
    (e : X → F) (f : Y → F) (ex : Empty → X) (ey : Empty → Y) (u : m.Y → X) (v : m.Y → Y)
    (h : ∀ i, e (u i) = f (v i)) (a : L' → L) (z : L → 𝓞 ℚ) (i : m.Tap) :
    Signal.rename e (m.tapSig u (Signal.rename ex (Signal.C (z ∘ a))) i) =
      Signal.comap a (Signal.rename f (m.tapSig v (Signal.rename ey (Signal.C z)) i)) := by
  cases i <;> simp [Mask.tapSig,h]

private theorem independent :
    ((V.prod W).maskBose (Sum.elim M N)
      (Sum.elim (fun i => x i ∘ Prod.fst) (fun i => y i ∘ Prod.snd))).reader t Z j =
      (V.maskBose M x).reader t Z j + (W.maskBose N y).reader t Z j := by
  rw [←Bose.reader_prod]
  refine Bose.reader_equiv _ _ _ _ _ (Equiv.refl _) (divide M N Mask.Y)
    (divide M N Mask.Tap) ?_ ?_ ?_ ?_
  · ext
    rfl
  · rintro (i|⟨i|i,u⟩)
    · exact Empty.elim i
    all_goals rfl
  · rintro (i|⟨i|i,u⟩)
    · exact Empty.elim i
    all_goals rfl
  intro i
  rcases i with i|⟨i|i,u⟩
  · exact Empty.elim i
  · exact tensor_tap (M i) (divide M N Mask.Y) Sum.inl Sum.inl Sum.inl
      (fun u => .inr ⟨.inl i,u⟩) (fun u => .inr ⟨i,u⟩)
      (fun _ => rfl) Prod.fst (x i) u
  · exact tensor_tap (N i) (divide M N Mask.Y) Sum.inr Sum.inl Sum.inl
      (fun u => .inr ⟨.inr i,u⟩) (fun u => .inr ⟨i,u⟩)
      (fun _ => rfl) Prod.snd (y i) u

theorem measured_prod :
    measured Z j t (V.prod W) (Sum.elim M N)
      (Sum.elim (fun i => x i ∘ Prod.fst) (fun i => y i ∘ Prod.snd)) =
    measured Z j t V M x + measured Z j t W N y := by
  simp only [measured_eq,independent,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_add,
    value_add,add_add_add_comm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
