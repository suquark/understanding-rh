module
public import RH.Coefficients.Family.SectorFamilySend
public import RH.Coefficients.Payments.SectorTicket
public import RH.Coefficients.Family.SectorFamilyBack
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
open PriceDescent.Window (Family)
open LocalData Graded Pressure.Exchange

variable {Ω : Type*} {G : Filter Ω} {R K L : Type} [CommRing R] [Field K]
variable {p : ℕ} {t : ℝ} {P H : AbsoluteValue K ℝ} {D : LocalData R K p}
    [CharZero K] [Fact p.Prime] {X ι : Type} [Finite X] [Finite ι]
open Comparison

variable {J : Comparison G D t L}
    (op : Operations J) (out : J.hot.Send D t) (ret : J.cold.Back D t)

include op out ret in
theorem sweep (T : Bose R L X) {Y : Type} [Finite Y] {e : X → Y} {U : J.Space Y}
    (em : (J.basic T).Into U e)
    (w : BoseWeight K L Y) (a : ℝ) (h : J.Stable U w a)
    (z : ι → Signal R L X) {f g : ι → PL} (q : ∀ i, LocalData.Sheet D T (z i) (f i) (g i))
    (j : ∀ i, (q i).I) (hr : ∀ i r, (U.atScale r).Read (Signal.rename e (z i)) 0) :
    let F := fun i => (q i).mask (j i)
    let n := fun i => (q i).n
    let b := fun i => (q i).code.eval (q i).gap
    J.hot.family (U.atScale 1) w (fun k => (F k).mask) (fun k => Signal.rename e (z k)) ≤
      J.cold.family (U.atScale (D.fraction t)) w (fun k => retMask D t (F k) (n k))
        (fun k => Signal.rename e (z k)) +
        value G (D.unitCost t * (a + (∑ᶠ i, b i) + (∑ᶠ i, (1 + 16 / (F i).radius)))) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing ι Y a with
  | h c ih =>
    intro F n b
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      rw [WRead.nil,WRead.nil,finsum_of_isEmpty,finsum_of_isEmpty,add_zero,add_zero]
      exact h.base
    | inr ne =>
      obtain ⟨i⟩ := ne
      have emb := J.fresh_into U (F i) (n i)
      have step := one_phase op em (q i) (j i)
      have hj : J.Stable (J.fresh U (F i) (n i)) (D.phaseWeight (Signal.rename e (z i)) w)
          (a + b i) := (h.rename emb).mul step
      have hlt : Nat.card {k // k ≠ i} < c := by
        rw [← hc]
        exact Finite.card_subtype_lt fun h => h rfl
      have pay := ih _ hlt (em.trans emb) _ _ hj
        (fun k : {k // k ≠ i} => z k)
        (fun k => q k) (fun k => j k)
        (fun k r => by
          rw [← Signal.rename_rename]
          exact (emb.go r).read (hr k r)) rfl
      dsimp only at pay
      rw [Comparison.fresh_eq,Comparison.fresh_eq] at pay
      let z' := fun k => Signal.rename e (z k)
      have fwd := out (U.atScale 1) w z' F n i (hr i 1)
      have rev := ret (U.atScale (D.fraction t)) w z' F n i
        (hr i (D.fraction t)) (q i).small
      simp only [z',Signal.rename_rename] at fwd rev
      refine fwd.trans
        ((add_le_add_left (pay.trans (add_le_add_left rev _)) _).trans ?_)
      let _ := Fintype.ofFinite ι
      rw [add_assoc,add_assoc,←value_add,←value_add]
      apply le_of_eq
      apply congrArg (_ + value G ·)
      simp only [finsum_eq_sum_of_fintype]
      rw [Fintype.sum_eq_add_sum_subtype_ne b i,
        Fintype.sum_eq_add_sum_subtype_ne (fun k => 1 + 16 / (F k).radius) i]
      ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
