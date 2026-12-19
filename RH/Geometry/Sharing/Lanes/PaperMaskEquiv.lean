module
public import RH.Geometry.Sharing.Bounds.PaperIndependent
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

private def relabel (e : α ≃ β) (F : Mask → Type) :
    Empty ⊕ (Σ i, F (N (e i))) ≃ Empty ⊕ (Σ i, F (N i)) :=
  Equiv.sumCongr (.refl Empty) (Equiv.sigmaCongrLeft (β := fun i => F (N i)) e)

omit [Finite L] [Finite L'] in
private theorem relabel_tap {X Y : Type} (m : Mask) (e : X → Y)
    (ex : Empty → X) (ey : Empty → Y) (u : m.Y → X) (v : m.Y → Y)
    (h : ∀ i, e (u i) = v i) (a : L → L') (z : L' → 𝓞 ℚ) (i : m.Tap) :
    Signal.rename e (m.tapSig u (Signal.rename ex (Signal.C (z ∘ a))) i) =
      Signal.comap a (m.tapSig v (Signal.rename ey (Signal.C z)) i) := by
  cases i <;> simp [Mask.tapSig,h]

theorem measured_equiv (f : L ≃ L') (e : α ≃ β)
    (hV : V = W.comap f) (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i) ∘ f) :
    measured Z j t V M x = measured Z j t W N y := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = (fun i => y (e i) ∘ f) := funext hx
  rw [measured_eq,measured_eq, e.sum_comp (fun i => (N i).dummy t)]
  apply congrArg (· + _)
  refine Bose.reader_equiv _ _ _ _ _ f (relabel N e Mask.Y) (relabel N e Mask.Tap) hV ?_ ?_ ?_
  · rintro (i|⟨i,u⟩)
    · exact Empty.elim i
    rfl
  · rintro (i|⟨i,u⟩)
    · exact Empty.elim i
    rfl
  rintro (i|⟨i,u⟩)
  · exact Empty.elim i
  exact relabel_tap (N (e i)) (relabel N e Mask.Y) Sum.inl Sum.inl
    (fun z => .inr ⟨i,z⟩) (fun z => .inr ⟨e i,z⟩) (fun _ => rfl) f (y (e i)) u

theorem measured_pow {n : ℕ} (hn : 0 < n) :
    measured Z j t (V.pow n) (fun i : Fin n × α => M i.2) (fun i l => x i.2 (l i.1)) =
    n • measured Z j t V M x := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [succ_nsmul,zero_smul,zero_add]
    refine measured_equiv _ _ _ _ _ _ _ _ _ (Equiv.funUnique _ _) (Equiv.uniqueProd _ _) ?_ ?_ ?_
    · ext
      simp
    · intro i
      rfl
    intro i
    rw [Subsingleton.elim i.1 (default : Fin 1)]
    rfl
  | succ n hn ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => L)
    rw [succ_nsmul,add_comm (G:=Panel (plus Z)),←ih,←measured_prod]
    symm
    refine measured_equiv _ _ _ _ _ _ _ _ _ e
      (optionProdEquiv.symm.trans (Equiv.prodCongr (finSuccEquiv n).symm (.refl _))) ?_ ?_ ?_
    · ext
      simp [Fin.forall_fin_succ,e]
    · rintro (_ | ⟨_, _⟩) <;> rfl
    rintro (_ | ⟨_, _⟩) <;> ext <;> simp [e,Function.comp_def]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
