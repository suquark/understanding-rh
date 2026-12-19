module
public import RH.Coefficients.Weights.FireTap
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
variable (S : Cook R K G v₀)

open BoseInsertion.Setup
variable [Finite L] [Finite X] (M : Mask)

def side := ∑ y, quote S.t (M.sideProfile y - (M.row y).pl)

private lemma side_formula :
    (model M.row (facets M) (fun j => coord j.1)).fire S.P S.j S.t 1 =
      value G (S.side M) := by
  unfold facets
  rw [← cost, S.diagonal]
  have hm (y : M.Y) := S.scalar_eq (side_taps M y)
  simp_rw [hm]
  unfold side
  exact (map_sum (⟨⟨value G,rfl⟩,value_add _⟩ : ℝ →+ Panel G) _ _).symm

lemma upper (T : Bose R L X) (w : BoseWeight K L X)
    {z : Signal R L X} {g : PL} (hz : T.Read z g) (h0 : M.profile 0 < g 0) :
    (T.mask M z).fire S.P S.j S.t (BoseWeight.rename Sum.inl w) ≤
      T.fire S.P S.j S.t w + value G (M.dummy S.t) +
      value G (quote S.t (M.profile - g)⁺) := by
  -- Before adding head taps, the head share can be read at the
  -- minimum of the input read and all side clauses.
  let c (i : Option M.Y) := i.elim g M.sideProfile
  let r := finInf c
  have rh : M.headProfile 0 < r 0 := by
    rw [PL.finInf_apply, lt_finInf_iff]
    rintro (_ | y)
    · rw [← M.profile_zero]; exact h0
    · exact (M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm
  -- Paying the side price plus head excess over r amounts
  -- to paying dummy plus whole-mask excess over g.
  have hcharge :
      (S.side M) + (quote S.t (M.headProfile - r)⁺) ≤
        M.dummy S.t + (quote S.t (M.profile - g)⁺) := by
    have e : M.headProfile ⊓ r = M.profile ⊓ g := by
      apply eq_of_forall_le_iff
      intro f
      simp only [r, Mask.profile, le_inf_iff, le_finInf_iff, Option.forall]
      rw [and_assoc, and_comm (b := f ≤ g)]
      rfl
    unfold side Mask.dummy
    rw [← Flat.quote_sum Finset.univ (fun y => M.sideProfile y - (M.row y).pl)
      (fun y => (side_taps M y).flat) (Flat.excess rh) S.ht,
      ← M.flat_dummyProfile.quote_add (Flat.excess h0) S.ht]
    apply le_of_eq
    congr 1
    apply PL.ext
    intro p
    change (∑ y, (M.sideProfile y - (M.row y).pl)) p + (M.headProfile p - r p)⁺ =
      M.dummyProfile p + (M.profile p - g p)⁺
    rw [M.dummyProfile_apply, excess, ← PL.inf_apply, e, PL.inf_apply, excess]
    simp only [PL.sum_apply,PL.sub_apply,Pair.pl_apply]
    abel
  -- U adds side rows + taps, V then adds head taps.
  let U := (T.addRows M.row).addTaps (facets M) (fun j => Signal.var (.inr j.1))
  let x := M.share Sum.inr (Signal.rename Sum.inl z) none
  let V := U.addTaps M.head (fun _ => x)
  have hU : U.fire S.P S.j S.t (BoseWeight.rename Sum.inl w) =
      T.fire S.P S.j S.t w + value G (S.side M) := by
    simpa only [S.side_formula, lin_coord] using
      fire_add_model S.P S.j S.hnv S.t T M.row (facets M) (fun j => coord j.1) w
  have e : T.Embeds U Sum.inl := (T.embeds_addRows M.row).trans (embeds_addTaps ..)
  have e' : U.Embeds V id := embeds_addTaps ..
  have hs (y : M.Y) (i : Option (M.J y)) :
      U.Taps (Signal.var (.inr y)) (M.sideFacet y i) :=
    taps_addTaps (T.addRows M.row) (facets M) (fun j => Signal.var (.inr j.1)) ⟨y, i⟩
  have hr : U.Read x r := by
    have h : U.Read (∑ y : M.Y, Signal.var (.inr y)) r :=
      .sum fun y _ => .mono (.finSup fun i => .tap (hs y i)) (finInf_le c (.some y))
    exact ((e.read hz).sub h).mono (le_inf (finInf_le c none) le_rfl)
  have hv : (T.mask M z).Embeds V id := by
    rw [mask_embeds_iff Function.injective_id]
    refine ⟨e.trans e', ⟨fun _ => rfl, ?_⟩⟩
    rintro (i | ⟨y, i⟩)
    · exact taps_addTaps U M.head (fun _ => x) i
    · have h := e'.taps (hs y (.some i))
      rw [Signal.rename_id] at h
      exact h
  rw [add_assoc, ← Panel.value_add]
  refine le_trans ?_ (add_le_add_right (value_le hcharge) _)
  rw [Panel.value_add, ← add_assoc, ← hU]
  exact (S.same hv (BoseWeight.rename Sum.inl w)).trans (S.taps U (BoseWeight.rename Sum.inl w) M.head hr rh)

end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
