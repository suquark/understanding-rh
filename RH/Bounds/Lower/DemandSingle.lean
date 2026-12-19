module
public import RH.Bounds.Lower.DemandFresh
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

variable [Nonempty E]

lemma center_read_single (V : View Plane E) (x : E → A) (s : Finset Plane) :
    ∀ᶠ u in G, J.center (V.read x (fun _ : Unit => s)) u = J.center (V ⊔ View.copies s x) u :=
  J.center_congr _ Shares.base_surjective (V.center_read_single x s).symm

lemma baseline_single (s : Finset Plane) :
    ∀ᶠ u in G, J.baseline A (fun _ : Unit => s) u = 0 := by
  filter_upwards [J.center_read_single A ⊥ (fun _ : Unit => (0:A)) s,J.center_bot (E:=Unit)]
    with u e z
  rw [baseline,e,bot_sup_eq,show View.copies s (fun _ : Unit => (0:A)) = ⊥ from
      View.ext fun _ _ _ => by simp,z]

lemma maskCost_single (V : View Plane E) (x : E → A) (s : Finset Plane) :
    ∀ᶠ u in G, J.maskCost V x (fun _ : Unit => s) u =
        J.center (V ⊔ View.copies s x) u - J.center V u := by
  filter_upwards [J.center_read_single A V x s,J.baseline_single A s] with u a b
  rw [maskCost,a,b,sub_zero]

lemma freshCost_single (s : Finset Plane) :
    ∀ᶠ u in G, J.freshCost A (fun _ : Unit => s) u = value A (span s) := by
  filter_upwards [J.maskCost_single A ⊥ (id : A → A) s,J.center_copies_value A s,
    J.center_bot (E:=A)] with u a b c
  rw [freshCost,a,bot_sup_eq,b,c,sub_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
