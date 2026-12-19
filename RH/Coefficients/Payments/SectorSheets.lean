module
public import RH.Bounds.PrimePowers.Balance.SectorDominance
public import RH.Coefficients.Family.SectorFamilySweep
public import RH.Coefficients.Budgets.PhaseRates
public import RH.Bounds.PrimePowers.Sector.SectorCover
public import RH.Coefficients.Masks.Read
public import RH.Coefficients.Bose.TapPL
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

attribute [local implicit_reducible] addRows addTaps mask masks
open Pressure.Exchange Comparison

variable {B : Type} [Field B] [CharZero B] {p : ℕ} [Fact p.Prime]
    {D : LocalData R B p} {t : ℝ} {X α : Type} [Finite X] [Finite α]

/-- The original and final masks use the same signals. Pay for the simple masks
between them using the single certificate attached to each signal. -/
theorem read_sheets {J : Comparison G D t L} (op : Operations J)
    (out : J.hot.Send D t) (rev : J.cold.Back D t) (free : Free J.hot.plain t)
    (T : Bose R L X) (M N : α → Mask) (x : α → Signal R L X)
    (hx : ∀ i, T.Read (x i) 0) (h0 : ∀ i, (M i).profile 0 < 0)
    (q : ∀ i, LocalData.Sheet D T (x i) (M i).profile (N i).profile) :
    measured J.hot.plain T M x t ≤ measured J.cold.plain T N x t +
      value G (D.unitCost t * LocalData.account q) := by
  let F := J.hot.plain
  let C := J.cold.plain
  have lo : Lower F t := WeightLower.plain _ op.lower
  have ret : Free C t := WeightFree.plain _ op.free
  let U := T.masks N x
  have emb := T.embeds_masks N x
  let next : α → Signal R L (X ⊕ Σ j, (N j).Y) := fun i => Signal.rename Sum.inl (x i)
  let g := fun i => (N i).profile
  have hr (i) : U.Read (next i) (0 ⊔ g i) :=
    Read.sup (emb.read (hx i)) (T.read_masks N x i)
  let cols i := (q i).I
  let A i := (q i).mask
  let n (i) (_ : cols i) := (q i).n
  let H (j : Σ i, cols i) := (A j.1 j.2).mask
  let v (j : Σ i, cols i) := next j.1

  let W := fun j : Σ i, cols i => retMask D t (A j.1 j.2) (n j.1 j.2)
  have step : measured F U H v t ≤ measured C U W v t +
      value G (D.unitCost t * LocalData.account q) := by
    have em : (J.basic T).Into (J.basic U) Sum.inl := by
      refine ⟨fun _ => rfl,fun r => ?_⟩
      simpa only [Comparison.basic,Weighted.zero_eval] using emb
    have cap := sweep op out rev T em 1 0 (J.integral_one _).stable
      (fun j : Σ i, cols i => x j.1) (fun j => q j.1) (fun j => j.2)
      (fun j r => by simpa only [Comparison.basic,Weighted.zero_eval] using emb.read (hx j.1))
    have eq (j : Σ i, cols i) : (W j).dummy t = (H j).dummy t := by
      simp [W,H,retMask,Mask.dummy]
    simp only [Comparison.basic,Weighted.zero_eval,WRead.family,map_one,zero_add] at cap
    simp only [measured,F,C,WRead.plain,bill,eq]
    rw [add_right_comm]
    exact add_le_add_left cap _
  have a := family_add F T M x N x lo
  have r : measured F U M next t ≤ measured F U H v t := by
    apply family_dom F U M next H v lo free
    intro i
    let f (o : Option (cols i)) := o.elim (0 ⊔ g i) (fun j => (A i j).profile)
    refine ⟨finSup f, Read.finSup ?_, ?_, fun point => ?_⟩
    · rintro (_ | j)
      · exact (U.embeds_masks H v).read (hr i)
      · exact U.read_masks H v ⟨i, j⟩
    · exact (h0 i).trans_le ((le_max_left _ _).trans (le_finSup f none 0))
    · rcases le_or_gt ((M i).profile point) (max 0 (g i point)) with h | h
      · exact h.trans (le_finSup f none point)
      · obtain ⟨j, hj⟩ := (q i).high point h
        exact hj.trans (le_finSup f (some j) point)

  have done : measured C U W v t ≤ C.run U := by
    unfold W
    apply family_free _ _ _ _ ret
    rintro ⟨i,j⟩
    have he := (D.edge_pos J.scalar.pos).le
    refine ⟨_,hr i,?_,?_⟩
    · rw [retMask,Mask.shift_profile_apply,(A i j).profile_zero]
      exact (lt_of_le_of_lt (add_le_of_nonpos_right
        (sub_nonpos.mpr ((neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le)).trans he)))
          (A i j).neg).trans_le (le_max_left ..)
    · intro P
      rw [retMask,Mask.shift_profile_apply]
      change (A i j).profile P + (-((n i j:ℝ) * D.beta) - D.edge t) ≤ max 0 (g i P)
      change ((q i).mask j).profile P + (-((q i).n * D.beta) - D.edge t) ≤ max 0 (g i P)
      linarith only [(q i).low j P,he]
  have cmp := a.trans (r.trans (step.trans (add_le_add_left done _)))
  apply cancel_value (d := bill N t)
  conv_rhs =>
    rw [add_right_comm]
    lhs
    rw [measured,add_assoc,←value_add,neg_add_cancel,value_zero,add_zero]
  exact cmp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
