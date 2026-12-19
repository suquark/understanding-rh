import RH.Geometry.Reflection.Lanes.IceRows
import Mathlib.Data.Fintype.Perm
import RH.Bounds.Cold.PairedHolds
import RH.Geometry.Reflection.Lanes.GateRealize
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open Filter Topology Real Certified Certified.Watch
open scoped Classical
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

open Twist
variable {q : ℕ} [Fact q.Prime] {n : ℕ} {S K₁ : Finset Plane} (P : Ice G (ZMod q))
local notation "word" => Fin n → ZMod q
local notation "perm" => Equiv.Perm (Fin n)

lemma raw_live (S K₁ : Finset Plane) (h : revealSite ∉ S) (n : ℕ) (q : ℕ) [Fact q.Prime]
    [Nonempty ↥S] :
    (rawAfter q n S K₁ revealSite).obj ≠ 0 := by
  rw [rawAfter,← twist_mirror (K:=ZMod q) _ _ h]
  exact twist_ne _ (Raw.label_ne _ _ _)

/-- A copy at the origin need not be stored. The word is read there
and the permutation is recovered from the convex hull of its sites. -/
lemma center_new (hs : 0 ∈ convexHull ℝ (↑S : Set Plane)) (hk : 0 ∈ K₁)
    (hb : revealSite ∉ S) :
    ∀ᶠ u in G, P.score u (rawAfter q n S K₁ revealSite).obj =
      P.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) u / Real.log 2 := by
  have : Nonempty ↥S := by
    by_contra h
    have e : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => h ⟨⟨i,hi⟩⟩
    simp [e] at hs
  let V := baseView q n S K₁ ⊔ View.copy revealSite permuted
  let A := (rawAfter q n S K₁ revealSite).obj
  have nz : A ≠ 0 := raw_live S K₁ hb n q
  have holds : V.Holds 0 id := by
    have x : V.Holds 0 Prod.fst := .actual fun _ _ e => e.1.1 hk
    have y : V.HoldsOn S Prod.snd := fun i hi => .actual fun _ _ e => e.1.2 hi
    exact x.pair (y.convexHull _ hs)
  have seat : ∀ᶠ u in G, Direct.seat (P.score u) V =
      P.val u ⟨A,mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩ := by
    filter_upwards [P.realized (S:=S) (K₁:=K₁) (n:=n) revealSite] with u h
    rw [h, P.score_pos u nz, div_mul_cancel₀ _ logTwo.ne']
  have cheap : ∀ᶠ u in G, P.center V u ≤ P.val u ⟨A,mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩ := by
    simp only [P.fixed_center]
    apply P.closed.le (f:=.var (Live.of V.center.layout _ (center_live V)))
      (g:=.var ⟨A,mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩)
    intro δ hd
    filter_upwards [eventually_map.mp (Direct.held P.table holds V le_rfl hd),seat] with u h e
    change Direct.valueAt (P.score u) V ≤ Direct.seat (P.score u) V + δ at h
    rw [P.score_center,P.fixed_center,e] at h
    exact h
  filter_upwards [seat,cheap,eventually_map.mp
    (Direct.seat_mono P.table (show V ≤ V.center from le_sup_left))] with u e a b
  change Direct.seat (P.score u) V ≤ Direct.valueAt (P.score u) V at b
  rw [e,P.score_center] at b
  rw [P.score_pos u nz,le_antisymm b a]

lemma center_start (hs : 0 ∈ convexHull ℝ (↑S : Set Plane)) (hk : 0 ∈ K₁) :
    ∀ᶠ u in G, P.center (baseView q n S K₁) u =
      Flat.width K₁ * (n * Real.log q) + Flat.width S * Real.log n.factorial := by
  let Y := View.copies K₁ (id : word → word)
  let permView := View.copies S (id : perm → perm)
  filter_upwards [P.center_prod Y permView,P.center_copies_width word K₁,
    P.center_copies_width perm S] with u cost sy sp
  change P.center Y u = _ at sy
  change P.center permView u = _ at sp
  have w : (Cell.hull S).width = Flat.width S := by
    apply Cell.width_of_convexHull
    rw [Cell.coe_hull]
    exact le_antisymm (convexHull_mono (Set.subset_insert ..))
      (convexHull_min (Set.insert_subset hs (subset_convexHull ℝ _)) (convex_convexHull ..))
  rw [show baseView q n S K₁ = Y.prod permView by rfl,cost,sy,sp,w,
    Cell.width_hull_of_zero_mem hk]
  simp [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_perm, Real.log_pow]

lemma center_inside {S K U : Finset Plane}
    (sub : (↑U : Set Plane) ⊆ convexHull ℝ (↑S : Set Plane))
    (V : View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n))) :
    ∀ᶠ u in G, P.center (baseView q n (S ∪ U) K ⊔ V) u = P.center (baseView q n S K ⊔ V) u := by
  have haveS : (baseView q n S K ⊔ V).center.HoldsOn S Prod.snd := by
    intro i hi
    exact .actual (fun _ _ h => h.1.1.2 hi)
  unfold baseView
  rw [View.copies_union,← sup_assoc,sup_right_comm _ (View.copies U Prod.snd)]
  exact P.center_sup_copies (haveS.convexHull.subset sub)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
