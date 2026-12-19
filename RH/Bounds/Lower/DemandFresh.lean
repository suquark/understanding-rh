module
public import RH.Bounds.Cold.PairedRead
import all RH.Digits.Labels.FreshCost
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

omit [AddCommGroup A] in
lemma center_copies_value [Nonempty A] (s : Finset Plane) :
    ∀ᶠ u in G, J.center (View.copies s (id : A → A)) u = value A (span s) := by
  rw [value_span]
  exact J.center_copies_width A s

variable [Nonempty ι] [Nonempty κ]

lemma center_read_fresh (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.center (View.read ⊥ (id : A → A) s) u = total A s := by
  cases nonempty_fintype ι
  let W := fun i => View.copies (s i) (id : A → A)
  have h : ∀ᶠ u in G, J.center (View.read ⊥ (id : A → A) s) u = J.center (View.pi W) u := by
    refine J.center_congr Shares.part (fun x => ⟨⟨_, x, rfl⟩, rfl⟩) ?_
    exact View.center_ext fun r hr a b => by simp [hr,W]
  filter_upwards [h,J.center_pi W,eventually_all.mpr (fun i => J.center_copies_value A (s i))]
    with u e a b
  rw [e,a,total,finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => b i

lemma freshCost_eq (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.freshCost A s u = total A s - J.baseline A s u := by
  filter_upwards [J.center_read_fresh A s,J.center_bot (E:=A)] with u h z
  rw [freshCost,maskCost,h,z,sub_zero]

lemma center_read_read_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    ∀ᶠ u in G, J.center ((View.read ⊥ (id : A → A) s).read Shares.base t) u =
      J.baseline A (Sum.elim s t) u := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  unfold baseline
  apply J.center_congr concat concat_surjective
  apply View.center_ext
  intro r hr a b
  simp [hr,concat]

lemma maskCost_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    ∀ᶠ u in G, J.maskCost (View.read ⊥ (id : A → A) s) Shares.base t u =
      J.freshCost A t u - J.freshCost A (Sum.elim s t) u := by
  filter_upwards [J.center_read_read_fresh A s t,J.center_read_fresh A s,
    J.freshCost_eq A t,J.freshCost_eq A (Sum.elim s t)] with u e a b c
  rw [maskCost,e,a,b,c,total_sumElim]
  abel

lemma maskCost_copies (x : Finset Plane) (t : κ → Finset Plane) :
    ∀ᶠ u in G, J.maskCost (View.copies x (id : A → A)) id t u =
      J.freshCost A t u - J.freshCost A (Sum.elim (fun _ : Unit => x) t) u := by
  filter_upwards [J.maskCost_fresh A (fun _ : Unit => x) t,
    J.maskCost_comap (View.copies x (id : A → A)) id t
      (Shares.base : Shares Unit (id : A → A) → A) Shares.base_surjective] with u h hc
  rw [← h,← J.maskCost_center (View.read ..),View.center_read_single,bot_sup_eq,
      J.maskCost_center]
  exact hc.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
