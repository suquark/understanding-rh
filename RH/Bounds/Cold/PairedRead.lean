module
public import RH.Bounds.Cold.IceMany
public import RH.Digits.Labels.FreshCost
public import RH.Digits.Labels.ReadEquiv
public import RH.Digits.Labels.CenteredPrice
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

variable {ι κ A B : Type} [Finite ι] [Finite κ] [Finite A] [Finite B]
    [AddCommGroup A] [AddCommGroup B]

def baseline (A : Type) [Finite A] [AddCommGroup A] (s : ι → Finset Plane) (u : Ω) :=
  J.center ((⊥ : View Plane Unit).read (fun _ => (0:A)) s) u

def maskCost (V : View Plane E) (x : E → A) (s : ι → Finset Plane) (u : Ω) :=
  J.center (V.read x s) u - J.center V u - J.baseline A s u

def freshCost (A : Type) [Finite A] [AddCommGroup A] (s : ι → Finset Plane) (u : Ω) :=
  J.maskCost ⊥ (id : A → A) s u

lemma center_congr [Nonempty E] [Nonempty F] {V : View Plane E} {W : View Plane F}
    (f : E → F) (hf : Function.Surjective f) (h : (W.comap f).center = V.center) :
    ∀ᶠ u in G, J.center V u = J.center W u := by
  filter_upwards [J.center_comap W f hf] with u price
  unfold center at price ⊢
  rw [h] at price
  exact price

lemma center_bot [Nonempty E] : ∀ᶠ u in G, J.center (⊥ : View Plane E) u = 0 := by
  filter_upwards [J.center_copies_width E ∅] with u h
  simpa using h

lemma center_same (V : View Plane E) (u : Ω) : J.center V.center u = J.center V u := by
  simp [center]

lemma maskCost_center (V : View Plane E) (x : E → A) (s : ι → Finset Plane) (u : Ω) :
    J.maskCost V.center x s u = J.maskCost V x s u := by
  simp only [maskCost, ← V.center_read, center_same]

variable [Nonempty E] [Nonempty F] [Nonempty ι] [Nonempty κ]

lemma maskCost_comap (V : View Plane E) (x : E → A) (s : ι → Finset Plane)
    (f : F → E) (hf : Function.Surjective f) :
    ∀ᶠ u in G, J.maskCost (V.comap f) (x ∘ f) s u = J.maskCost V x s u := by
  filter_upwards [J.center_comap (V.read x s) _ (Shares.mapBase_surjective hf x),
    J.center_comap V f hf] with u a b
  rw [maskCost,maskCost,View.read_comap,a,b]

lemma maskCost_swap (V : View Plane E) (x : E → A) (s : ι → Finset Plane)
    (y : E → B) (t : κ → Finset Plane) :
    ∀ᶠ u in G, J.maskCost V x s u + J.maskCost (V.read x s) (fun a => y a.base) t u =
      J.maskCost V y t u + J.maskCost (V.read y t) (fun a => x a.base) s u := by
  unfold maskCost
  rw [V.read_swap]
  filter_upwards [J.center_comap ((V.read y t).read (fun a => x a.base) s) _ (Shares.swap ι κ x y).surjective] with u h
  rw [h]
  abel

lemma maskCost_prod_fst (V : View Plane E) (W : View Plane F)
    (x : E → A) (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.maskCost (V.prod W) (fun a => x a.1) s u = J.maskCost V x s u := by
  unfold maskCost
  rw [V.read_prod]
  filter_upwards [J.center_comap ((V.read x s).prod W) _ (Shares.prod ι x F).surjective,
    J.center_prod V W,J.center_prod (V.read x s) W] with u h a b
  rw [h,a,b]
  abel

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
