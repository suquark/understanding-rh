module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Weights.FireUpper
public import RH.Geometry.Sharing.Lanes.PaperParallel
import all RH.Coefficients.Masks.Proof
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R L X Y I J : Type} [CommRing R]

namespace Cook
variable (S : Cook R K G v₀) (hcal : S.P.Calibrated)
include hcal

open BoseInsertion.Setup
variable [Finite L] [Finite X] (M : Mask)
private lemma independent :
    ∃ _ : Flat (baseAt M ∅),
    value G (quote S.t (baseAt M ∅)) =
    (model M.row (fun j : Σ y, Option (M.J y) ⊕ M.I => columns M j.1 j.2)
      (fun j => coord j.1)).fire S.P S.j S.t := by
  have he : baseAt M ∅ = ∑ y, (env (columns M y) - (M.row y).pl) := by
    simp only [baseAt, floor_empty, columns, env_join, Finset.sum_empty,
      sub_zero, sub_self, add_zero]
    rfl
  rw [he]
  have hs (y : M.Y) : TopTap (columns M y) (M.row y) :=
    (side_taps M y).join fun i => .inr (M.head_lt i y)
  refine ⟨Flat.sum _ (fun y => (hs y).flat), ?_⟩
  have zero : quote S.t 0 = 0 := Flat.quote_zero S.ht
  have sum := Flat.quote_sum Finset.univ _ (fun y => (hs y).flat) Flat.zero S.ht
  simp only [zero,add_zero] at sum
  rw [← cost, S.diagonal, sum]
  have hm (y : M.Y) := S.scalar_eq hcal (hs y)
  simp_rw [hm]
  exact map_sum (⟨⟨value G,rfl⟩,value_add _⟩ : ℝ →+ Panel G) _ _

private lemma fixed_rows {T : Bose R Unit M.Y} (h : M.Applied T id 0) (u : Finset M.Y)
    (done : ∀ y ∉ u, ∀ i, T.Taps (Signal.var y) (M.head i)) :
    ∃ _ : Flat (baseAt M u),
    value G (quote S.t (baseAt M u)) ≤ T.fire S.P S.j S.t := by
  classical
  induction u using Finset.induction_on generalizing T with
  | empty =>
    obtain ⟨hi, he⟩ := S.independent hcal M
    refine ⟨hi, he.le.trans (S.mono (f := id) ?_)⟩
    rw [model_embeds_iff _ _ _ Function.injective_id]
    simp only [lin_coord]
    refine ⟨h.row, ?_⟩
    rintro ⟨y, i | i⟩
    · exact h.sideFacet y i
    · exact done y (by simp) i
  | @insert y u hy ih =>
    let V := T.addTaps M.head fun _ => Signal.var y
    have he : T.Embeds V id := embeds_addTaps ..
    have hV := h.rename he
    rw [Function.id_comp, Signal.rename_id] at hV
    have dV : ∀ x ∉ u, ∀ i, V.Taps (Signal.var x) (M.head i) := by
      intro x hx i
      by_cases e : x = y
      · subst x
        exact taps_addTaps T M.head (fun _ => Signal.var y) i
      · simpa only [Signal.rename_id] using he.taps (done x (by simp [hx,e]) i)
    obtain ⟨hi, hb⟩ := ih hV dV
    have hf := (floor_iff M u _).mp le_rfl
    have hr : T.Read (Signal.var y) (M.sideProfile y ⊔ floorAt M u) := by
      refine .sup (h.tappedShare (some y)).read ?_
      have e := M.sum_share (L := Unit) (R := R) id 0
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (some y), M.share_some, id_eq,
        add_eq_zero_iff_eq_neg] at e
      rw [e]
      refine Read.neg (.sum fun c _ => ?_)
      rcases c with ⟨_ | x, hx⟩
      · exact (h.tappedShare none).read.mono hf.1
      · by_cases e : x ∈ u
        · exact (h.tappedShare (some x)).read.mono (hf.2 x e)
        · have : T.Read (Signal.var x) M.headProfile := .finSup fun i =>
            .tap (done x (by simpa [e] using (fun h => hx (congrArg some h)) : x ∉ insert y u) i)
          exact this.mono hf.1
    have h0 : M.headProfile 0 < (M.sideProfile y ⊔ floorAt M u) 0 :=
      ((M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm).trans_le le_sup_left
    have hv := hb.trans (S.taps hcal T M.head hr h0)
    have ha := Flat.excess h0
    have eq : baseAt M (insert y u) = baseAt M u -
        (M.headProfile - (M.sideProfile y ⊔ floorAt M u))⁺ :=
      PL.ext fun p => eq_sub_of_add_eq (base_step M hy p).symm
    rw [eq]
    refine ⟨hi.sub ha, ?_⟩
    have hq := ha.quote_add (hi.sub ha) S.ht
    rw [add_sub_cancel] at hq
    rw [eq_sub_of_add_eq' hq.symm,Panel.value_sub_le]
    exact hv

lemma stationary_dummy {T : Bose R Unit M.Y} (h : M.Applied T id 0) :
    value G (M.dummy S.t) ≤ T.fire S.P S.j S.t := by
  obtain ⟨_,H⟩ := S.fixed_rows hcal M h Finset.univ (by simp)
  rw [base_full] at H
  exact H

lemma stationary_lower (T : Bose R L X) (z : Signal R L X) :
    T.fire S.P S.j S.t + value G (M.dummy S.t) ≤
      (T.mask M z).fire S.P S.j S.t := by
  -- The linear part of the new taps (in mask variables)
  -- is just the dummy model.
  let offset : M.Tap → Signal R L X := Sum.elim (fun _ => z) (fun _ => 0)
  have e : M.tapSig Sum.inr (Signal.rename Sum.inl z) =
      fun i => Signal.lin (coeff M i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (offset i) := by
    funext i
    rw [mask_tapSig]
    cases i <;> simp [offset]
  rw [mask, e]
  refine le_trans (add_le_add le_rfl ?_)
    (fire_affine_lower S.P S.j S.hnv S.t T M.row M.tapLoc (coeff M) offset)
  refine S.stationary_dummy hcal M ⟨fun _ => rfl, fun i => ?_⟩
  rw [mask_tapSig, show Sum.elim (fun _ => 0) (fun _ => 0) i =
    (0 : Signal R Unit M.Y) by cases i <;> rfl, add_zero]
  exact model_taps _ _ _ i
end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
