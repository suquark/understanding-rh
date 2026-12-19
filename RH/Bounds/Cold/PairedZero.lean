module
public import RH.Bounds.Lower.DemandWeightedRead
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)
variable [Nonempty E] {ι A : Type} [Finite ι] [Nonempty ι] [Finite A] [AddCommGroup A]

lemma maskCost_eq_zero_of_has (V : View Plane E) (x : E → A) (s : ι → Finset Plane)
    (p : ι → E → A) (hp : ∀ e, ∑ᶠ i, p i e = x e)
    (h : ∀ i t, t ∈ s i → V.center.Has t (p i)) :
    ∀ᶠ u in G, J.maskCost V x s u = 0 := by
  filter_upwards [J.free_price (Y:=1) (x:=x) (s:=s) one_ne_zero V.separates_center p hp
    (fun _ => V.has_center_zero _) h] with u e
  rw [← V.center_read] at e
  change J.center (V.read x s) u = J.center V u + J.baseline A s u at e
  rw [maskCost,e]
  abel

lemma maskCost_eq_zero {V : View Plane E} {x : E → A} {s : ι → Finset Plane} (h : V.Shared x s) :
    ∀ᶠ u in G, J.maskCost V x s u = 0 := by
  obtain ⟨p,hp,h⟩ := h
  let U := View.join fun i => View.copies (s i) (p i)
  have h₁ : ∀ᶠ u in G, J.center (V ⊔ U) u = J.center V u := J.center_sup_join_copies _ _ h
  have h₂ : ∀ᶠ u in G, J.center ((V ⊔ U).read x s) u = J.center (V.read x s) u := by
    rw [View.sup_read]
    exact J.center_sup_join_copies s (fun i => p i ∘ Shares.base) fun i =>
      (h i).pull_center ((V.comap_le_read x s).trans (V.read x s).le_center)
  have h₃ : ∀ᶠ u in G, J.maskCost (V ⊔ U) x s u = 0 := by
    apply J.maskCost_eq_zero_of_has _ _ _ p hp
    exact fun i t ht _ _ e => e.1.2 i ht
  filter_upwards [h₁,h₂,h₃] with u a b c
  simpa only [maskCost,a,b] using c

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
