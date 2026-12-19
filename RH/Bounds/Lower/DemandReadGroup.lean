module
public import RH.Bounds.Lower.DemandSingle
public import RH.Bounds.Cold.PairedPositive
public import RH.Bounds.Cold.PairedZero
public import RH.Digits.Labels.Baseline
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

open Read Profile
variable (A : Type) [AddCommGroup A] [Finite A]
variable {ι κ : Type} [Finite ι] [Finite κ]

variable [Nonempty ι] [Nonempty κ]
section
variable {A} [Nonempty E] (V : View Plane E) (x : E → A)

lemma maskCost_group
    (hex : ∀ t : κ → Finset Plane, ∀ᶠ u in G, J.freshCost A t u = value A (mask t)) {s : ι → Finset Plane} {t : κ → Finset Plane}
    (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    ∀ᶠ u in G, J.maskCost V x s u ≤ J.maskCost V x t u := by
  filter_upwards [J.maskCost_swap V x s x t,J.maskCost_eq_zero ((V.shared_read x t).group h),
    J.maskCost_nonneg hex (V.read x s) (fun a => x a.base) t] with u hs zero nonneg
  rw [zero,add_zero] at hs
  exact hs ▸ le_add_of_nonneg_right nonneg

end

lemma freshCost_equiv (s : ι → Finset Plane) (f : κ ≃ ι) :
    ∀ᶠ u in G, J.freshCost A (s ∘ f) u = J.freshCost A s u := by
  have eq {F : Type} [Finite F] [Nonempty F] (x : F → A) : ∀ᶠ u in G,
      J.center (View.read ⊥ x (s ∘ f)) u = J.center (View.read ⊥ x s) u := by
    let r (b : Shares κ x) : Shares ι x :=
      ⟨b.base,b.part ∘ f.symm,(finsum_comp_equiv f.symm (f:=b.part)).trans b.sum_part⟩
    have hr : Function.Surjective r := fun b =>
      ⟨⟨b.base,b.part ∘ f,(finsum_comp_equiv f (f:=b.part)).trans b.sum_part⟩,
        Shares.ext rfl (by funext j; simp [r])⟩
    refine J.center_congr r hr (View.center_ext fun p hp a b => ?_)
    simp only [View.rel_comap,View.rel_read,View.rel_bot,true_and,hp,false_implies]
    rw [← f.forall_congr_right]
    simp [r]
  filter_upwards [eq (id:A → A),eq (fun _ : Unit => (0:A))] with u a b
  rw [freshCost, freshCost,maskCost,maskCost,baseline,baseline,a,b]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
