module
public import RH.Geometry.Sharing.Lanes.PaperMaskEquiv
public import RH.Geometry.Width.Width
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K : Subfield ℂ} [NumberField K] {L X I : Type} [Finite L] [Finite X] [Finite I]
  (Z : Kit K)

open Panel

theorem reader_letters (a : Graded K L X I) [Subsingleton (Deg X I)] [Nonempty L]
    (h : ∀ l, a.coeff l 0 = 1) :
    a.reader Z ≤ showRows (plus Z)
      (fun _ : Unit => fun u => u.H (seen a.label.center (1 : L → K))) := by
  have ne : seen a.label.center (1 : L → K) ≠ 0 :=
    Raw.obj_ne.mpr ((not_congr ((View.separates_center _).expand_eq_zero (1 : L → K))).mpr one_ne_zero)
  apply Costs.of_le
  rintro ⟨⟨n,d⟩,hn,hd⟩
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0, Subsingleton.elim ..⟩⟩, fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  let e := Equiv.prodUnique (Fin n → L) (Word n d)
  have hv : (a.label.center.pow n).comap e = a.sectorView n d := by
    ext s x y
    exact ⟨fun p => ⟨p, fun i => by rw [Subsingleton.elim x.2 y.2]⟩,fun p => p.1⟩
  have ht (x) : a.sector n d x = tpow (1 : L → K) n (e x) := by
    exact Finset.prod_congr rfl fun i _ => (congrArg (a.coeff (x.1 i))
      (Subsingleton.elim _ 0)).trans (h _)
  refine ⟨(),?_⟩
  filter_upwards [qequiv Z e hv ht,qrep Z _ ne n] with u hu hp
  have sc : a.score d = 0 := (congrArg a.score (Subsingleton.elim _ 0)).trans (map_zero _)
  simp only [reading,evaluation,sc,hu,hp,add_zero]
  exact le_of_eq (mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
variable {K : Subfield ℂ} [NumberField K] {L α : Type} [Finite L] [Fintype α]
  (Z : Kit K) (j : 𝓞 ℚ →+* K) (t : ℝ) (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ)
open Panel
variable {L' β : Type} [Finite L'] [Fintype β]
    (W : View Plane L') (N : β → Mask) (y : β → L' → 𝓞 ℚ)
attribute [local implicit_reducible] Bose.empty Bose.prod Bose.masks Bose.addRows Bose.addTaps

theorem measured_letters [Nonempty L] [IsEmpty α] (s : Finset Plane) :
    measured Z j t (View.copies s (id : L → L)) M x ≤
      value (plus Z) ((Cell.hull s).width * log (Nat.card L)) := by
  rw [measured_eq,Fintype.sum_empty,neg_zero,value_zero,add_zero,Bose.reader,Cell.width_hull]
  let V := View.copies s (id : L → L)
  let a := data j V M x t
  have h (l) : a.coeff l 0 = 1 := by
    simp [a,data,Bose.graded_coeff]
  let : IsEmpty ((V.maskBose M x).map j).I :=
    inferInstanceAs (IsEmpty (Empty ⊕ (Σ i, (M i).Tap)))
  refine (Graded.reader_letters Z a h).trans ?_
  intro _ ε he
  refine ⟨{()},?_⟩
  filter_upwards [(issued Z).eventually (trial_center_copies Z s L he)] with u hu
  exact ⟨(),Finset.mem_singleton_self (),by rw [add_zero]; exact sub_le_iff_le_add'.mp (abs_le.mp hu).2⟩

theorem measured_labels [Nonempty L'] (s : Finset Plane) :
    measured Z j t (V.prod (View.copies s (id : L' → L'))) M (fun i => x i ∘ Prod.fst) ≤
    measured Z j t V M x + value (plus Z) ((Cell.hull s).width * log (Nat.card L')) := by
  let E : Empty → Mask := Empty.elim
  let z : Empty → L' → 𝓞 ℚ := Empty.elim
  refine le_trans ?_ (add_le_add le_rfl (measured_letters Z j t E z s))
  rw [← measured_prod]
  refine le_of_eq (measured_equiv _ _ _ _ _ _ _ _ _ (.refl _) (Equiv.sumEmpty α Empty).symm ?_
    (fun _ => rfl) (fun _ => rfl))
  ext
  rfl

theorem measured_free [Nonempty L'] :
    measured Z j t (V.prod (⊥ : View Plane L')) M (fun i => x i ∘ Prod.fst) ≤
    measured Z j t V M x := by
  simpa [View.copies_empty,Cell.width_hull] using
    measured_labels (L':=L') Z j t V M x ∅

theorem measured_copy {J : Type} [Fintype J] [Nonempty J] (s : Plane) (g : L → J) :
    measured Z j t (V ⊔ View.copy s g) M x ≤
      measured Z j t V M x + value (plus Z) (‖s‖ * log (Nat.card J)) := by
  let W := V.prod (View.copy s (id : J → J))
  have h : V.comap Prod.fst ≤ W := le_sup_left
  have k := decode Z j t V M x W s g h
    (fun a => if g a.1 = a.2 then 1 else 0)
    (fun a i => if a.2 = i then 1 else 0)
    (by intro a b p; simp only [show a.2 = b.2 from p.2 rfl])
    (by intro l i; simp)
  refine le_trans (show measured Z j t (V ⊔ View.copy s g) M x ≤
      measured Z j t W M (fun i => x i ∘ Prod.fst) from k) ?_
  simpa [W] using measured_labels (L':=J) Z j t V M x {s}
end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
