module
public import RH.Bounds.Cold.PairedSplit
public import RH.Digits.Recovery.Low.PairedSites

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

open Direct Fan Birth NumberField
variable {S T : State} {f : Hom S T} {e : ℝ}

private lemma cuts_compare {f : T.E → S.E} (h : CutsAt S T f e) (U V : View Plane S.E) :
    ∀ᶠ u in G, J.center (T.view ⊔ U.comap f) u - J.center (S.view ⊔ U) u ≤
       J.center (T.view ⊔ V.comap f) u - J.center (S.view ⊔ V) u + e := by
  induction h with
  | stable S => simp
  | weaken _ le ih =>
    exact (ih U V).mono fun _ h => h.trans (add_le_add le_rfl le)
  | @concat S T R f g a b _ _ ih jk =>
    filter_upwards [ih U V,jk (U.comap f) (V.comap f)] with u p q
    rw [View.comap_comap,View.comap_comap] at q
    linarith only [p,q]
  | split P S x A B q W hu hx fit cost defect =>
    simp only [sup_right_comm (S.view.comap Prod.fst),← View.comap_sup]
    have hx' := hx.mono (View.center_mono (show S.view ≤ S.view ⊔ U from le_sup_left))
    filter_upwards [J.split_charge P x A B _ q W hu hx' fit cost defect,
      J.lower_exact P x A B (S.view ⊔ V)] with u hi lo
    exact hi.trans (add_le_add lo le_rfl)

private lemma cuts_compare_read {f : T.E → S.E} (h : CutsAt S T f e) (U V : View Plane S.E)
    {ι M : Type} [Finite ι] [Nonempty ι] [AddCommGroup M] [Finite M]
    (x : S.E → M) (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.center (T.view ⊔ U.comap f) u - J.center (S.view ⊔ U) u ≤
       J.center ((T.view ⊔ V.comap f).read (x ∘ f) s) u - J.center ((S.view ⊔ V).read x s) u + e := by
  induction h with
  | stable S => simp
  | weaken _ le ih =>
    exact (ih U V x).mono fun _ h => h.trans (add_le_add le_rfl le)
  | @concat S T R f g a b _ _ ih jk =>
    filter_upwards [ih U V x,jk (U.comap f) (V.comap f) (x ∘ f)] with u p q
    rw [View.comap_comap,View.comap_comap,Function.comp_assoc] at q
    linarith only [p,q]
  | split P S y A B q W hu hx fit cost defect =>
    simp only [sup_right_comm (S.view.comap Prod.fst),← View.comap_sup]
    have hx' := hx.mono (View.center_mono (show S.view ≤ S.view ⊔ U from le_sup_left))
    filter_upwards [J.split_charge P y A B _ q W hu hx' fit cost defect,
      J.split_read P y A B (S.view ⊔ V) x s] with u hi lo
    exact hi.trans (add_le_add lo le_rfl)

theorem path_compare (h : Born f e) (U V : View Plane S.E) :
    ∀ᶠ u in G, J.center (T.view ⊔ U.comap f) u - J.center (S.view ⊔ U) u ≤
       J.center (T.view ⊔ V.comap f) u - J.center (S.view ⊔ V) u + e :=
  J.cuts_compare h.path U V

theorem path_compare_read (h : Born f e) (U V : View Plane S.E)
    {ι M : Type} [Finite ι] [Nonempty ι] [AddCommGroup M] [Finite M]
    (x : S.E → M) (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.center (T.view ⊔ U.comap f) u - J.center (S.view ⊔ U) u ≤
       J.center ((T.view ⊔ V.comap f).read (x ∘ f) s) u - J.center ((S.view ⊔ V).read x s) u + e :=
  J.cuts_compare_read h.path U V x s

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
