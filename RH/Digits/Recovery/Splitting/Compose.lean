module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Splitting.SplitRun
import Mathlib.Data.Nat.Log

public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Recovery.Splitting.Wall
public import RH.Digits.Recovery.Splitting.Basic
public import RH.Geometry.Width.Cell
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Holds
public import RH.Digits.Recovery.Circuits.Defs

import RH.Digits.Recovery.Splitting.Tree
import RH.Digits.Recovery.Geometry.ExactTips
import RH.Digits.Arithmetic.Width
import RH.Geometry.Width.Generate
import RH.Digits.Recovery.Circuits.Square

/-!
# Composition of binary splits along the fan

This is the recursive step of “A partition into angular sectors” in the
paper. Each slot belongs to one leaf. The number of gates is the
number of slots minus one, independent of depth.

-/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth IntegerPad
open scoped Classical

private def gates (Q : ℝ) (l r : ℕ) : ℝ := ((r : ℝ) - l) / Q ^ 160

private def growth (Q : ℝ) (d : ℕ) : ℝ := d * (1000 * log Q)

variable {n : ℕ} {Q : ℝ}

/-- Choose logarithmic search depth and bound total loss and width increment. -/
private lemma budget (q : 10000 ≤ Q) (hn : n ≤ Q) :
    let d := Route.depth n + 1
    gates Q 0 (n+2) ≤ 1 / Q ∧
      growth Q d ≤ 10000 * log Q ^ 2 ∧ Q + growth Q d ≤ Q ^ 4 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  let k := Nat.log 2 (n+2)
  have lo : 2^k ≤ n+2 := Nat.pow_log_le_self 2 (by omega)
  let d := k + 1 + 1
  change gates Q 0 (n+2) ≤ 1/Q ∧ growth Q d ≤ _ ∧ Q + growth Q d ≤ _
  have pow_bd : (2 : ℝ) ^ d ≤ Q ^ 2 := by
    have : (2 : ℝ) ^ k ≤ n + 2 := by exact_mod_cast lo
    rw [pow_succ, pow_succ]
    nlinarith
  constructor
  · unfold gates
    push_cast
    rw [div_le_div_iff₀ (by positivity) q0, one_mul]
    calc
      _ ≤ Q ^ 2 * Q := by gcongr; nlinarith
      _ = Q ^ 3 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ q1 (by decide)
  have depth_bd : d ≤ 4 * log Q := by
    have l := log_le_log (by positivity) pow_bd
    rw [log_pow, log_pow] at l
    have : (d : ℝ) * (1 - (2 : ℝ)⁻¹) ≤ _ :=
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num))
        (by positivity)
    push_cast at l
    linarith
  have lp := log_nonneg q1
  have growth_bd : growth Q d ≤ 10000 * log Q ^ 2 := by
    calc
      _ ≤ 4 * log Q * (1000 * log Q) := by unfold growth; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨growth_bd, ?_⟩
  calc
    _ ≤ Q + 10000 * log Q ^ 2 := by gcongr
    _ ≤ Q ^ 3 + Q * Q ^ 2 := by
      have q3 : Q ≤ Q ^ 3 := le_self_pow₀ q1 (by decide)
      have := log_le_self q0.le
      gcongr
    _ = 2 * Q ^ 3 := by ring
    _ ≤ Q ^ 4 := by rw [pow_succ' Q 3]; gcongr; linarith

/-! ## The recursive step -/

private def place (Q : ℝ) (U : Cell) (path : Finset Plane) : Cell :=
  U ⊔ path.sup (wall Q)

private lemma place_insert (Q : ℝ) (U : Cell) (path : Finset Plane) (v : Plane) :
    place Q U (insert v path) = place Q U path ⊔ wall Q v := by
  rw [place, place, Finset.sup_insert, sup_assoc, sup_comm (wall Q v)]

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]

/-- On [l,r], count r-l gates. Outside this interval all packets are zero.
Thus the parent merely places packets. No slot ever needs two nonzero values. -/
private lemma assemble (q : 10000 ≤ Q)
    {a : ℚ} (eqQ : (a:ℝ) = Q)
    (split : ∀ v : Plane, v ≠ 0 → ExactSites.Rational v → StrongBinary K Q v)
    (U : Cell) (f : Fan n)
    {path : Finset Plane} {d l r : ℕ} {t : Route n} (tree : Route.Valid f t path d l r)
    (s : Finset Plane) (hs : Cell.hull s = place Q U path)
    (b : Finset ExactSites.Coord) (rs : b.image ExactSites.point = s)
    (S : State) (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h)
    (cap : h + growth Q d ≤ Q ^ 4)
    (wx : ∀ e, WidthLE (x e) h)
    (hx : S.center.HoldsOn (place Q U path) x) :
    Build S (gates Q l r) (fun T g (y : T.E → Bin n → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn (place Q U (f.sides i)) (fun e => y e i)) ∧
      (∀ e i, WidthLE (y e i) (h + growth Q d)) ∧
      ∀ e i, slot i < l ∨ r < slot i → y e i = 0) (t.Encodes a b x) := by
  have lp : 0 ≤ log Q := log_nonneg (by linarith)
  have gp (d : ℕ) : 0 ≤ growth Q d := by unfold growth; positivity
  induction tree generalizing S h s b with
  | @leaf path d l i hi he =>
    refine ⟨S,.id S,(Born.refl S).mono (by simp [gates]),
      (fun e j => if j = i then x e else 0), ?_,Route.leaf_ok i⟩
    intro T g
    dsimp only [Function.comp_def]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simp only [↓reduceIte]
        exact (hx.pull g.map).subset
          (show place Q U (f.sides i) ≤ place Q U path from
            sup_le_sup le_rfl (Finset.sup_mono hi))
      · simp only [ite_eq_right eq]
        exact fun _ _ => View.holds_const ..
    · intro e j
      split
      · exact (wx _).mono (le_add_of_nonneg_right (gp _))
      · exact WidthLE.zero
    · intro _ j hj
      exact ite_eq_right (by rintro rfl; omega)
  | @fork path d l r c u v m w val ne _ _ _ _ plus minus =>
    have cur : h ≤ Q ^ 4 := (le_add_of_nonneg_right (gp _)).trans cap
    obtain ⟨T,F,pay,y,hy,halves⟩ :=
      split w ne ⟨m,val⟩ S _ s hs ⟨b,rs⟩ x h0 cur wx hx
    have next0 : 0 ≤ h + 1000 * log Q := by positivity
    have step : h + 1000 * log Q + growth Q d = h + growth Q (d+1) := by
      unfold growth
      push_cast
      ring
    have nextcap : h + 1000 * log Q + growth Q d ≤ Q ^ 4 := step.trans_le cap
    obtain ⟨-, hh, hh', hw, hw'⟩ := hy T (.id T)
    obtain ⟨M,G,paid,yp,hyp,up⟩ :=
      plus (s ∪ tips Q w) (by rw [Cell.hull_union,hs,hull_tips,place_insert])
        (b ∪ ExactSites.tips a m) (by rw [Finset.image_union,rs,ExactSites.tips_spec,eqQ,val])
        T (fun e => (y e).1) next0 nextcap hw (by rw [place_insert]; exact hh)
    obtain ⟨N,H,fee,ym,hym,down⟩ :=
      minus (s ∪ tips Q (-w)) (by rw [Cell.hull_union,hs,hull_tips,place_insert])
        (b ∪ ExactSites.tips a (-m)) (by
          rw [Finset.image_union,rs,ExactSites.tips_spec,eqQ,ExactSites.point_neg,val])
        M (fun e => (y (G e)).2) next0 nextcap (fun e => hw' _)
        (by rw [place_insert]; exact hh'.pull G.map)
    refine ⟨N,F.trans (G.trans H), (pay.trans (paid.trans fee)).mono
      (le_of_eq (by unfold gates; push_cast; ring)),fun e i => yp (H e) i + ym e i,?_,
      Route.branch_ok (halves a m b eqQ val rs) up down⟩
    intro R g
    obtain ⟨sm, hm, wm, zm⟩ := hym R g
    obtain ⟨sp, hp, wp, zp⟩ := hyp R (H.trans g)
    dsimp only [Function.comp_apply,Hom.trans_apply] at sp sm wp wm zp zm
    refine ⟨?_, fun i => (hp i).map₂ (hm i) (· + ·), ?_, ?_⟩
    · intro e
      simp only [Function.comp_apply,Finset.sum_add_distrib,sp e,sm e]
      exact (hy R (G.trans (H.trans g))).1 e
    · intro e i
      dsimp only [Function.comp_apply]
      rw [← step]
      rcases lt_or_ge c (slot i) with h' | h'
      · rw [zm e i (.inr h'), add_zero]
        exact wp e i
      · rw [zp e i (.inl (by omega)), zero_add]
        exact wm e i
    · intro e i ho
      dsimp only [Function.comp_apply]
      rw [zp e i (by omega), zm e i (by omega), add_zero]

private lemma hull (t : Finset Plane) : Cell.hull (t.biUnion (tips Q)) = t.sup (wall Q) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty,Cell.hull_empty,Finset.sup_empty]; rfl
  | @insert v t hv ih =>
    rw [Finset.biUnion_insert,Cell.hull_union,hull_tips,ih,Finset.sup_insert]

/-- Arithmetic control of every leaf of the actual fan. The code depends
on the supplied rational directions and initial coordinates only. -/
public theorem fan_output (q : 10000 ≤ Q) {a : ℚ} (eqQ : (a:ℝ) = Q)
    (split : ∀ v : Plane, v ≠ 0 → ExactSites.Rational v → StrongBinary K Q v)
    (f : Fan n) (dirs : Route.Directions n) (cert : dirs.Describes f) (hn : n ≤ Q)
    (S : State) (U : Cell) (b : Finset ExactSites.Coord)
    (hs : Cell.hull (b.image ExactSites.point) = U)
    (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h) (hn' : h ≤ Q)
    (wx : ∀ e, WidthLE (x e) h) (hx : S.center.HoldsOn U x) :
    Build S (1/Q) (fun T g (y : T.E → Bin n → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn ↑(U ⊔ Cell.hull ((f.sides i).biUnion (tips Q))) (fun e => y e i)) ∧
      ∀ e i, WidthLE (y e i) (h + 10000 * log Q ^ 2))
      ((Route.full dirs).Encodes a b x) := by
  obtain ⟨loss_bd,growth_bd,cap⟩ := budget q hn
  obtain ⟨T,g,pay,y,ok,out⟩ := assemble q eqQ split U f (Route.full_ok cert) _
    (by simpa only [place,Finset.sup_empty,sup_bot_eq] using hs)
    b rfl S x h0 (by linarith) wx (by simpa only [place,Finset.sup_empty,sup_bot_eq] using hx)
  refine ⟨T,g,pay.mono loss_bd,y,?_,out⟩
  intro V i
  obtain ⟨s',held,w,_⟩ := ok V i
  refine ⟨s',fun j => ?_,fun e j => (w e j).mono (by linarith)⟩
  rw [hull]
  exact held j

public lemma wall_bound (q : 10000 ≤ Q) (f : Fan n) (i : Bin n) (P : Plane)
    (h : P ∉ f.inside i) :
    Q * ‖P‖ ≤ (Cell.hull ((f.sides i).biUnion (tips Q))).support P := by
  rw [hull]
  rw [mem_inside_iff] at h
  push Not at h
  obtain ⟨v, hv, hp⟩ := h
  exact (wall_support (by linarith : 1 ≤ Q) (f.side_ne_zero hv) hp).trans
    (Cell.support_mono (Finset.le_sup (f := wall Q) hv) P)

public theorem gap_output {a : ℚ} (eqQ : (a:ℝ) = Q)
    (split : ∀ v : Plane, v ≠ 0 → ExactSites.Rational v → StrongBinary K Q v)
    (S : State) (U : Cell) (b : Finset ExactSites.Coord)
    (hs : Cell.hull (b.image ExactSites.point) = U)
    (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h) (hn : h ≤ Q^4)
    (wx : ∀ e, WidthLE (x e) h) (hx : S.center.HoldsOn U x) :
    Build S (1/Q^160) (fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn ↑(U ⊔ Cell.seg !₂[3*Q^10,-(Q^210)]) (fun e => (y e).1) ∧
      T.center.HoldsOn ↑(U ⊔ Cell.seg !₂[3*Q^10,  Q^210]) (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * log Q)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * log Q))
      (Halves K a ![0,1] b x) := by
  obtain ⟨v,hv,ev,lo,hi⟩ := gap_tips Q
  have e : ExactSites.point ![0,1] = v := by
    rw [ev, ExactSites.point_pair]
    push_cast
    rfl
  obtain ⟨T,f,paid,y,valid,out⟩ :=
    split v hv ⟨_,e⟩ S U _ hs ⟨_,rfl⟩ x h0 hn wx hx
  refine ⟨T,f,paid,y,?_,out a _ b eqQ e rfl⟩
  intro R i
  obtain ⟨s,ha,hb,w⟩ := valid R i
  exact ⟨s, ha.subset (sup_le_sup le_rfl lo), hb.subset (sup_le_sup le_rfl hi), w⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
