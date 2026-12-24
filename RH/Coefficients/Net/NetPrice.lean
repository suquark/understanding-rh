module
public import RH.Coefficients.Net.NetWorks
public import RH.Coefficients.Net.NetStartPrice
public import RH.Coefficients.Net.NetTerminal
public import RH.Bounds.PrimePowers.Balance.SectorDominance
import Mathlib.Tactic.Linarith
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}
variable {C : Tables G R K L p}
namespace Board
variable {B : Board C S X} {V : Board C S Y} {W : Board C S Z}
variable {i : X → Y} {j : Y → Z}

open PriceDescent.Window (Family)
variable [Finite I] [Fact p.Prime] [Finite L] [CharZero K] [Finite X]
variable {ι : Type} [Finite ι]
variable (hot : Family G C.P (id : Plane → Plane))
  (cold : Family G C.H (id : Plane → Plane))
  (cover : hot.Covers cold 0) (hc : IsNonarchimedean C.H)
  (eh : C.hot = (hot.readout C.D.φ C.t C.hs.ultra (L:=L)))
  (ec : C.cold = (cold.readout C.D.φ C.t hc (L:=L)))

omit [Finite I] [Fact p.Prime] [Finite L] [CharZero K] in
/-- Once the representative of one request has been constructed, move
that request into the weighted table. The unprocessed requests refer to
the same old rows. At the cold price use the available read of x. -/
theorem consume (B : Board C S X)
    (M : ι → Mask) (x : ι → Signal R L I) (i : ι)
    {q : Signal R L X} {a ε : ℝ} {f g : PL} (ha : 0 ≤ a)
    (hx : T.Read (x i) 0) (hg : T.Read (x i) g)
    (hp : 0 < ε) (hn : (M i).profile 0 < 0)
    (fit : ∀ P, (M i).profile P + ε ≤ f P)
    (low : ∀ P, (M i).profile P ≤ max 0 (g P) + a)
    (ok : B.Bound (x i) q a f (ε/2)) :
    let V := B.append (M i) a q ok.charge
    B.ask M x ≤ V.ask (fun j : {j // j ≠ i} => M j) (fun j => x j) ∧
    C.cold.run V.low ≤ C.cold.run B.low + value G ((M i).dummy C.t) := by
  dsimp only
  constructor
  · rw [ask,ask,B.append_hot,C.hot.last _ M _ i,← commute_readout]
    let N := fun j : {j // j ≠ i} => M j
    let y := fun j : {j // j ≠ i} => Signal.rename B.inc (x j)
    have emb := B.high.embeds_masks N y
    apply replace_one C.lh C.fh (emb.read ((B.in_table 1 0).read hx)) hn
        (f := f - PL.const (ε/2))
    · have r := ok.hot.rename emb
      rw [shadow,map_sub] at r
      exact r.strong ((B.high.masks N y).embeds_mask _ _)
    · exact ⟨_,half_pos hp,fun P => by
        simp only [PL.sub_apply,PL.const_apply]; linarith only [fit P]⟩
  · rw [B.append_cold]
    let N := (M i).shift (-a)
    have neg : N.profile 0 < 0 := by
      simp only [N,Mask.shift_profile_apply]
      exact (add_le_of_nonpos_right (neg_nonpos.mpr ha)).trans_lt hn
    have read : B.low.Read (Signal.rename B.inc (x i)) N.profile :=
      ((B.in_table 0 _).read (hx.sup hg)).mono fun P => by
        simp only [N,Mask.shift_profile_apply,PL.sup_apply,PL.zero_apply]
        linarith only [low P]
    have c : Ready B.low (Signal.rename B.inc (x i) - Signal.rename Sum.inl q)
        (f - PL.const (ε/2+a)) := by
      simpa only [Signal.rename_id,shadow] using ok.cold.strong (Embeds.refl _)
    have cmp := (shadow_on C.lc C.fc ((B.in_table 0 _).read hx) neg c
      ⟨_,half_pos hp,fun P => by
        simp only [N,Mask.shift_profile_apply, PL.sub_apply,PL.const_apply]
        linarith only [fit P]⟩).2 read
    simpa only [N,Mask.dummy,Mask.shift_dummyProfile] using cmp

include cover hc eh ec in
/-- Process the requests in any order, using one ordinary append at a
time. There is a single corrected comparison at the empty family. -/
theorem substitute (B : Board C S X)
    (M : ι → Mask) (x : ι → Signal R L I)
    (n : ι → ℕ) (f g : ι → PL) (ε : ι → ℝ)
    (hx : ∀ i, T.Read (x i) 0) (hg : ∀ i, T.Read (x i) (g i))
    (hp : ∀ i, 0 < ε i) (hn : ∀ i, (M i).profile 0 < 0)
    (fit : ∀ i P, (M i).profile P + ε i ≤ f i P)
    (low : ∀ i P, (M i).profile P ≤ max 0 (g i P) + n i * C.D.beta)
    (cert : ∀ i, Receipt.With S (n i) (x i) (f i)) :
    B.ask M x ≤ C.cold.run B.low +
      value G ((Nat.card S:ℝ)*((p:ℝ)-1)*C.D.beta/C.t) + value G (bill M C.t) := by
  induction h : Nat.card ι using Nat.strong_induction_on generalizing X ι with
  | h m ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      simpa only [ask,C.hot.nil,bill,finsum_of_isEmpty,value_zero,add_zero]
        using B.terminal hot cold cover hc eh ec
    | inr non =>
      obtain ⟨i⟩ := non
      have lt : Nat.card {j // j ≠ i} < m := by
        rw [← h]
        exact Finite.card_subtype_lt fun e => e rfl
      obtain ⟨_,_,V,k,mv,q,ok⟩ := works (C:=C) (cert i) B _ (half_pos (hp i))
      obtain ⟨r,hi,lo⟩ := mv.price
      have step := V.consume M x i (mul_nonneg (Nat.cast_nonneg _) C.D.beta_pos.le)
        (hx i) (hg i) (hp i) (hn i) (fit i) (low i) ok
      let W := V.append (M i) _ q ok.charge
      have rest := ih _ lt W (fun j : {j // j ≠ i} => M j) (fun j => x j)
        (fun j => n j) (fun j => f j) (fun j => g j) (fun j => ε j)
        (fun j => hx j) (fun j => hg j) (fun j => hp j) (fun j => hn j)
        (fun j => fit j) (fun j => low j) (fun j => cert j) rfl
      apply cancel_value (d:=r)
      refine ((hi M x).trans (step.1.trans rest)).trans ?_
      refine (add_le_add_left (add_le_add_left
        (step.2.trans (add_le_add_left lo _)) _) _).trans ?_
      let _ := Fintype.ofFinite ι
      simp only [bill,finsum_eq_sum_of_fintype]
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy C.t) i, value_add]
      exact le_of_eq (by ac_rfl)

include cover hc eh ec in
theorem price (T : Bose R L I) (S : Finset (Seed T p))
    (M : ι → Mask) (x : ι → Signal R L I)
    (n : ι → ℕ) (f g : ι → PL) (ε : ι → ℝ)
    (hx : ∀ i, T.Read (x i) 0) (hg : ∀ i, T.Read (x i) (g i))
    (hp : ∀ i, 0 < ε i) (hn : ∀ i, (M i).profile 0 < 0)
    (fit : ∀ i P, (M i).profile P + ε i ≤ f i P)
    (low : ∀ i P, (M i).profile P ≤ max 0 (g i P) + n i * C.D.beta)
     (cert : ∀ i, Receipt.With S (n i) (x i) (f i)) :
    measured C.hot T M x C.t ≤
      C.cold.run T + value G ((Nat.card S:ℝ)*((p:ℝ)-1)*C.D.beta/C.t) := by
  have prime := (Fact.out : Nat.Prime p).pos
  obtain ⟨a,ha,ca⟩ := start_reference C T S prime C.D.beta_pos.le
  have cmp := substitute hot cold cover hc eh ec (start C T S) M x n f g ε hx hg hp hn fit low cert
  rw [ha,ca] at cmp
  apply cancel_value (d:=a)
  unfold measured
  refine le_trans ?_ ((add_le_add_left cmp (value G (-bill M C.t))).trans ?_)
  · exact le_of_eq (by ac_rfl)
  rw [add_assoc _ (value G (bill M C.t)),← value_add,add_neg_cancel,value_zero,add_zero]
  exact le_of_eq (by ac_rfl)

end Board
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
