module
public import RH.Geometry.Sharing.Polygon.Pair
public import RH.Geometry.Sharing.Polygon.Hull
import Mathlib.Tactic.Linarith

/-! Apply the two-endpoint comparison along a finite sequence of
triangles. All copies refer to the same observed function. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice

open Flat
variable {K E X : Type} [Field K] [Finite E] [Finite X] [Nonempty X]
    {Ω : Type*} {G : Filter Ω} (P : PPrice K G) {s t : Finset Plane}
    (h : E → X) {T : E → K} {V : View Plane E}

private lemma drop {U W : View Plane E} (hu : V ≤ U) (l : U ≤ W)
    (nz : V.expand T ≠ 0) : ∀ᶠ w in G, P.seen U T w ≤ P.seen W T w :=
  price_mono P (View.ires_mono _ T l) (live (View.ires_mono (⊤ : Subring K) T hu) nz)

theorem Chain.apply (seq : Chain s t) (cal : P.Calibrated)
    (ha : ∀ a ∈ s, V.Has a h) (nz : V.expand T ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, P.seen (V ⊔ View.copies t h) T w ≤
      P.seen V T w + (width t - width s)*log (Nat.card X) + δ := by
  induction seq generalizing V δ with
  | refl s =>
    simp only [sup_eq_left.mpr (View.copies_le_iff.mpr ha),sub_self,zero_mul,add_zero]
    exact Eventually.of_forall fun _ => le_add_of_nonneg_right hd.le
  | @one s t a b c step =>
    have hle : V ⊔ View.copies t h ≤ V ⊔ View.copy c h := by
      refine sup_le le_sup_left (View.copies_le_iff.mpr ?_)
      intro z hz
      rcases Finset.mem_insert.mp (step.sub hz) with rfl|h'
      · exact View.copy_le_iff.mp le_sup_right
      · exact (ha z h').mono le_sup_left
    rw [step.exact_gain]
    filter_upwards [pair P cal h (ha a step.left) (ha b step.right) c nz hd,
      drop P le_sup_left hle nz] with w e f
    exact f.trans e
  | @trans s t u _ _ first second =>
    have mid : V ≤ V ⊔ View.copies t h := le_sup_left
    have nm := live (View.ires_mono (⊤ : Subring K) T mid) nz
    have has (a) (h' : a ∈ t) := (View.has_copies h' h).mono
      (le_sup_right (a:=V))
    have hle : V ⊔ View.copies u h ≤ V ⊔ View.copies t h ⊔ View.copies u h :=
      sup_le_sup_right mid _
    filter_upwards [first ha nz (half_pos hd),second has nm (half_pos hd),
      drop P le_sup_left hle nz] with w e f g
    linarith only [e,f,g]

theorem gain (cal : P.Calibrated)
    (V : View Plane E) (T : E → K) (h : E → X) (nz : V.expand T ≠ 0)
    (s t : Finset Plane) (hs : s.Nonempty) (ha : ∀ a ∈ s, V.Has a h)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, P.seen (V ⊔ View.copies t h) T w ≤
      P.seen V T w + (width (s ∪ t) - width s)*log (Nat.card X) + δ := by
  have eq : V ⊔ View.copies (s ∪ t) h = V ⊔ View.copies t h := by
    rw [View.copies_union,←sup_assoc,sup_eq_left.mpr (View.copies_le_iff.mpr ha)]
  rw [← eq]
  exact (grow hs t).apply P h cal ha nz hd

end PlanarPrice
end
