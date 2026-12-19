module
public import RH.Bounds.Cold.IceWidth
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Flat.Cap
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

lemma center_mono [Nonempty E] {V W : View Plane E} (h : V ≤ W) :
    ∀ᶠ u in G, b.center V u ≤ b.center W u := by
  filter_upwards [eventually_map.mp (Direct.mono b.table h)] with u eq
  simpa only [b.score_center] using eq

lemma center_comap_le [Nonempty E] [Nonempty F] (V : View Plane E) (f : F → E) :
    ∀ᶠ u in G, b.center (V.comap f) u ≤ b.center V u := by
  filter_upwards [eventually_map.mp (Direct.pull b.table V f)] with u eq
  simpa only [b.score_center] using eq

lemma center_comap [Nonempty E] [Nonempty F] (V : View Plane E) (f : F → E)
    (hf : Function.Surjective f) : ∀ᶠ u in G, b.center (V.comap f) u = b.center V u := by
  obtain ⟨g,hg⟩ := hf.hasRightInverse
  filter_upwards [b.center_comap_le V f,b.center_comap_le (V.comap f) g] with u a c
  rw [View.comap_comap,show f ∘ g = id from funext hg,View.comap_id] at c
  exact le_antisymm a c

lemma center_prod [Nonempty E] [Nonempty F] (V : View Plane E) (W : View Plane F) :
    ∀ᶠ u in G, b.center (V.prod W) u = b.center V u + b.center W u := by
  filter_upwards [eventually_map.mp (Direct.prod b.table V W)] with u eq
  simpa only [b.score_center] using eq

lemma center_pi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (V : ∀ i, View Plane (A i)) :
    ∀ᶠ u in G, b.center (View.pi V) u = ∑ i, b.center (V i) u := by
  filter_upwards [eventually_map.mp (Direct.batch b.table V)] with u eq
  simpa only [b.score_center] using eq

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
