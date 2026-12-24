module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Bounds.Cold.PairedHolds
public import RH.Geometry.Width.Axis
import RH.Digits.Labels.Cell

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window
variable {Ω : Type*} {μ : Filter Ω} {K E G : Type}
  [Field K] [Finite E] [Nonempty E] {V A B C : View Plane E} {s : Finset Plane} {x : E → G}

/-- Only the central tuple is needed. An extension adds observations on that tuple. -/
def Free (p : Ice μ K) (V A : View Plane E) : Prop :=
  ∀ W, V ≤ W → ∀ b : ℕ, 0 < b → ∀ᶠ u in μ,
    p.center (W ⊔ A) u ≤ p.center W u + 1/(b:ℝ)

variable {p : Ice μ K}

lemma Free.step (h : Free p V A) (g : Free p (V ⊔ A) B) (e : C ≤ A ⊔ B) :
    Free p V C := by
  intro W hw b hb
  have pos : 0 < 2*b := by positivity
  have le : W ⊔ C ≤ (W ⊔ A) ⊔ B := by rw [sup_assoc]; exact sup_le_sup_left e _
  filter_upwards [p.center_mono le,h W hw _ pos,g _ (sup_le_sup hw le_rfl) _ pos] with u l a c
  have half : 1/((2*b:ℕ):ℝ) = (1/(b:ℝ))/2 := by push_cast; ring
  rw [half] at a c
  linarith

lemma Free.sup (h : Free p V A) (g : Free p V B) : Free p V (A ⊔ B) :=
  h.step (B:=B) (fun W hw => g W (le_sup_left.trans hw)) le_rfl

lemma Free.join {ι : Type} [Fintype ι] {U : ι → View Plane E}
    (h : ∀ i, Free p V (U i)) : Free p V (View.join U) := by
  rw [View.join_eq_sup]
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty =>
    intro W _ b _
    simp only [Finset.sup_empty,sup_bot_eq]
    exact .of_forall fun _ => le_add_of_nonneg_right (by positivity)
  | insert i t _ ih =>
    rw [Finset.sup_insert]
    exact (h i).sup ih

private lemma copied {J : Ice μ K} (h : V.center.HoldsOn s x) :
    Free J V (View.copies s x) := by
  intro W hw b _
  filter_upwards [J.center_sup_copies (h.mono (View.center_mono hw))] with u eq
  exact eq.trans_le (le_add_of_nonneg_right (by positivity))

private lemma covered {J : Ice μ K} {U : Cell} (h : V.center.HoldsOn U x)
    (hs : ∀ P, (Cell.hull s).support P ≤ U.support P) : Free J V (View.copies s x) :=
  copied (View.holdsOn_hull_iff.mp (h.subset ((Cell.support_le_support ..).mp hs)))

omit [Finite E] [Nonempty E] in
private lemma held {U : Cell} (e : View.copies U.vertices x ≤ V) : V.center.HoldsOn U x := by
  have hc := View.copies_le_iff.mp (e.trans V.le_center)
  simpa using ((View.holdsOn_hull_iff (V:=V) (s:=U.vertices) (x:=x)).mpr (fun z hz => (hc z hz).holds))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
