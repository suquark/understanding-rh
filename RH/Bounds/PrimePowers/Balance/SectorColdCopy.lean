module
public import RH.Bounds.Lower.DemandCenter
public import RH.Coefficients.Wires.FireView

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

lemma comap_bound [Nonempty E] [Nonempty F] (V : View Plane E) (f : F → E) :
    ∀ᶠ u in G, b.center (V.comap f) u ≤ b.center V u := by
  have h := b.toFamily.view_ires (trivAV_ultra k)
    (View.ires_center_comap (Family.disc (trivAV_ultra k)) V f (1 : E → k))
  filter_upwards [h] with u g
  rw [←WithBot.coe_le_coe, b.coe_center,b.coe_center]
  exact g

lemma comap_exact [Nonempty E] [Nonempty F] (V : View Plane E) (f : F → E)
    (surj : Function.Surjective f) :
    ∀ᶠ u in G, b.center (V.comap f) u = b.center V u := by
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  filter_upwards [b.comap_bound V f,b.comap_bound (V.comap f) g] with u a c
  rw [View.comap_comap,hg.comp_eq_id,View.comap_id] at c
  exact le_antisymm a c

lemma range_copy_eq [Nonempty E] {A : Type} (s : Plane) (x : E → A) :
    ∀ᶠ u in G, b.center (View.copy s x) u = ‖s‖ * log (Nat.card (Set.range x)) := by
  let V := View.copy s (id : Set.range x → Set.range x)
  have cod : V.comap (Set.rangeFactorization x) = View.copy s x := by
    ext; simp [V,Set.rangeFactorization,Subtype.ext_iff]
  have two : V.center = View.copies {s,0} id := by
    ext; simp [V,or_imp]
  filter_upwards [b.comap_exact V _ Set.rangeFactorization_surjective,
    b.toFamily.see_two_money (trivAV_ultra k) s 0 (Set.range x),
    b.channel s 0 (Set.range x)] with u e a linkpay
  rw [←cod,e,center,cost,two]
  rw [b.toFamily.on_live _ _ (wires_ne k (Set.range x))] at a
  refine a.trans ?_
  rw [dist_zero_right] at linkpay
  exact linkpay

lemma range_copy [Nonempty E] {A : Type} (s : Plane) (x : E → A) :
    ∀ᶠ u in G, ‖s‖ * log (Nat.card (Set.range x)) ≤ b.center (View.copy s x) u :=
  (b.range_copy_eq s x).mono fun _ h => h.ge

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
