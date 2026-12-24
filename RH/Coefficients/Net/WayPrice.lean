module
public import RH.Coefficients.Net.NetWay
public import RH.Coefficients.Payments.SectorOrder
public import RH.Coefficients.Masks.Read
public import RH.Coefficients.Family.SectorFamily
import Mathlib.Tactic.Linarith

/-! Remove a sequence of auxiliary masks when pricing one fixed mask.
Only the scalar reference of each auxiliary mask has to cancel. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L X Y : Type} [CommRing R]
  {F : Readout G R L} {t : ℝ}

attribute [local implicit_reducible] addRows addTaps mask

private theorem commute (F : Readout G R L) [Finite X] (T : Bose R L X)
    (A M : Mask) (z x : Signal R L X) :
    F.run ((T.mask A z).mask M (Signal.rename Sum.inl x)) =
    F.run ((T.mask M x).mask A (Signal.rename Sum.inl z)) := by
  let e := swapRight X A.Y M.Y
  let g := swapRight T.I A.Tap M.Tap
  refine F.equiv _ _ e g rfl ?_ ?_ ?_
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  rintro ((i | i) | i)
  · change Signal.rename e (Signal.rename Sum.inl (Signal.rename Sum.inl (T.tap i))) =
      Signal.rename Sum.inl (Signal.rename Sum.inl (T.tap i))
    simp only [Signal.rename_rename]
    rfl
  · change Signal.rename e (Signal.rename Sum.inl (A.tapSig Sum.inr
      (Signal.rename Sum.inl z) i)) =
      A.tapSig Sum.inr (Signal.rename Sum.inl (Signal.rename Sum.inl z)) i
    simp only [Signal.rename_rename, Mask.rename_tapSig]
    rfl
  change Signal.rename e (M.tapSig Sum.inr
      (Signal.rename Sum.inl (Signal.rename Sum.inl x)) i) =
      Signal.rename Sum.inl (M.tapSig Sum.inr (Signal.rename Sum.inl x) i)
  simp only [Signal.rename_rename, Mask.rename_tapSig]
  rfl

variable {T : Bose R L X} {U : Bose R L Y} {e : X → Y} [hx : Finite X]

theorem Way.free_back [hy : Finite Y] (path : Way T U e)
    (lo : Lower F t) (hi : Free F t) (M : Mask) (x : Signal R L X)
    (h : F.run (U.mask M (Signal.rename e x)) ≤ F.run U + value G (M.dummy t)) :
    F.run (T.mask M x) ≤ F.run T + value G (M.dummy t) := by
  revert hx hy
  induction path with
  | refl => intro _ _ h; simpa only [Signal.rename_id] using h
  | @mask X T A z g hr hA =>
    intro _ _ h
    rw [commute] at h
    apply cancel_value (d := A.dummy t)
    refine (lo (T.mask M x) A _).trans (h.trans ?_)
    exact (add_le_add_left (hi T A hr (hA 0) (fun p => (hA p).le)) _).trans_eq
      (add_right_comm _ _ _)
  | @trans X Y Z T U V e d first _ ih ih' =>
    intro _ _ h
    have := first.finite
    exact ih x (ih' (Signal.rename e x) (by simpa only [Signal.rename_rename] using h))

/-- Choose the temporary reading to within half the margin.  The same
auxiliary sequence then suffices for every point of the mask profile. -/
theorem Ready.free {x : Signal R L X} {f : PL} (r : Ready T x f)
    (lo : Lower F t) (hi : Free F t) (M : Mask)
    (gap : ∃ δ : ℝ, 0 < δ ∧ M.profile ≤ f - PL.const δ) :
    F.run (T.mask M x) ≤ F.run T + value G (M.dummy t) := by
  obtain ⟨δ,hδ,h⟩ := gap
  obtain ⟨Y,U,e,path,hr⟩ := r (δ/2) (half_pos hδ)
  have := path.finite
  have hM (p : Plane) : M.profile p < (f - PL.const (δ/2)) p := by
    exact (h p).trans_lt (sub_lt_sub_left (half_lt_self hδ) _)
  exact path.free_back lo hi M x (hi U M hr (hM 0) (fun p => (hM p).le))

/-- If one input has the mask read, so does the other in a temporary
extension. At zero both are strictly better, using the central read of x. -/
theorem shadow_on {T : Bose R L X} {M : Mask} {x y : Signal R L X}
    (lo : Lower F t) (hi : Free F t) (hx : T.Read x 0) (neg : M.profile 0 < 0)
    {f : PL} (r : Ready T (x-y) f) (gap : ∃ δ : ℝ, 0 < δ ∧ M.profile ≤ f - PL.const δ) :
    (T.Read y M.profile → F.run (T.mask M x) ≤ F.run T + value G (M.dummy t)) ∧
    (T.Read x M.profile → F.run (T.mask M y) ≤ F.run T + value G (M.dummy t)) := by
  obtain ⟨δ,hδ,h⟩ := gap
  obtain ⟨Y,U,e,path,hr⟩ := r (δ/2) (half_pos hδ)
  have := path.finite
  let g := f - PL.const (δ/2)
  have hM (p : Plane) : M.profile p < g p :=
    (h p).trans_lt (sub_lt_sub_left (half_lt_self hδ) _)
  rw [map_sub] at hr
  have at_zero : M.profile 0 < (M.profile ⊔ (0 ⊓ g)) 0 :=
    (lt_min neg (hM 0)).trans_le (le_max_right _ _)
  have bound : M.profile ≤ M.profile ⊔ (0 ⊓ g) := le_sup_left
  have diff := hr.mono (show M.profile ≤ g from fun p => (hM p).le)
  have center := path.embeds.read hx
  constructor
  · intro hy
    have read := diff.add_same (path.embeds.read hy)
    rw [sub_add_cancel] at read
    exact path.free_back lo hi M x
      (hi U M (read.sup (center.mono inf_le_left)) at_zero bound)
  · intro hx'
    have read := ((path.embeds.read hx').sub diff).mono (le_inf le_rfl le_rfl)
    have mid := center.sub hr
    rw [sub_sub_cancel] at read mid
    exact path.free_back lo hi M y (hi U M (read.sup mid) at_zero bound)


/-- On the high table first append the representative, then read the
original signal using the strict gap on the error. Only this inequality
will be needed by the next request. -/
theorem replace_one {M : Mask} {x y : Signal R L X}
    (lo : Lower F t) (hi : Free F t) (hx : T.Read x 0) (neg : M.profile 0 < 0)
    {f : PL} (r : Ready (T.mask M y) (Signal.rename Sum.inl (x-y)) f)
    (gap : ∃ δ : ℝ, 0 < δ ∧ M.profile ≤ f - PL.const δ) :
    F.run (T.mask M x) ≤ F.run (T.mask M y) := by
  apply cancel_value (d := M.dummy t)
  refine (lo _ M (Signal.rename Sum.inl y)).trans ?_
  rw [commute]
  rw [map_sub] at r
  exact (shadow_on lo hi ((T.embeds_mask M y).read hx) neg r gap).1
    (T.applied_mask M y).read

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
