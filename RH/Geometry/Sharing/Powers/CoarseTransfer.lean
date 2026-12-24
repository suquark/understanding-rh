module
public import RH.Geometry.Sharing.Powers.CoarseFamily
public import RH.Geometry.Sharing.Polygon.Gain
public import RH.Geometry.Sharing.Lanes.PaperView
import Mathlib.Tactic.Linarith

/-! Transfer a triangle comparison in natural units to prices in bits.
If distinct assignments give the same tuple of observations, the old
sites already determine the copied letter on that tuple. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window
open Filter Real
open scoped Classical

namespace Certified.Watch.Width
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}

def Exposure (F : Filter (Obj K Plane → ℝ)) : Prop :=
  ∀ {E X : Type} [Finite E] [Finite X] [Nonempty X]
    (V : View Plane E) (T : E → K) (x : E → X) (s t : Finset Plane),
    s.Nonempty → (∀ i ∈ s, V.Has i x) → V.expand T ≠ 0 → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ p in F, p (seen (V ⊔ View.copies t x) T) * log 2 ≤
      p (seen V T) * log 2 + (Flat.width (s ∪ t) - Flat.width s) * log (Nat.card X) + δ

theorem exposure_of_copy (C : PlanarPrice.PPrice K G) (cal : C.Calibrated)
    (p : Ω → Obj K Plane → ℝ)
    (price : ∀ u (x : Live K Plane), p u x.val * log 2 = C.val u x) :
    Exposure (G.map p) := by
  intro E X _ _ _ V T x s t hs hx nz δ hd
  have nz' : (V ⊔ View.copies t x).expand T ≠ 0 := by
    have r : (seen (V ⊔ View.copies t x) T).Res (seen V T) :=
      Obj.res_obj.mpr (View.ires_mono (⊤ : Subring K) T le_sup_left).res
    exact Raw.obj_ne.mp (r.ne (Raw.obj_ne.mpr nz))
  have eval (u : Ω) (W : View Plane E) (hw : W.expand T ≠ 0) :
      p u (seen W T) * log 2 = C.seen W T u := by
    rw [Family.seen,C.on_live W.layout _ hw]
    exact price u (Live.of _ _ hw)
  apply eventually_map.mpr
  filter_upwards [PlanarPrice.gain C cal V T x nz s t hs hx hd] with u h
  rwa [eval u _ nz',eval u _ nz]

theorem trial_exposure (Z : Kit K) :
    Exposure (trial Z) := by
  have h : Exposure ((trial Z).map id) :=
    exposure_of_copy (coarseFamily Z) (coarse_calibrated Z) id (fun _ _ => rfl)
  rw [Filter.map_id] at h
  exact @h

theorem gain_of_exposure {F : Filter (Obj K Plane → ℝ)} (h : Exposure F)
    (A : Type) [Finite A] [Nonempty A] {s t : Finset Plane}
    (hs : s.Nonempty) (sub : s ⊆ t) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in F, (p (tag K t A) - p (tag K s A)) * log 2 ≤
      (Flat.width t - Flat.width s) * log (Nat.card A) + δ := by
  have alive : (View.copies s (id : A → A)).expand (1 : A → K) ≠ 0 := by
    have h : seen (View.copies s (id : A → A)) (1 : A → K) ≠ 0 := by
      rw [seen_copies K hs]
      exact Raw.label_ne K _ A
    exact Raw.obj_ne.mp h
  have step := h (View.copies s (id : A → A)) 1 id s t hs
    (fun _ hi => View.has_copies hi id) alive hd
  rw [← View.copies_union,Finset.union_eq_right.mpr sub,seen_copies K hs,
    seen_copies K (hs.mono sub)] at step
  filter_upwards [step] with p hp
  rw [sub_mul]
  linarith only [hp]

end Certified.Watch.Width
end
