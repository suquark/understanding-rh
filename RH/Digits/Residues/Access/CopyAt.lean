module
public import RH.Coefficients.Masks.Read
public import RH.Digits.Recovery.Columns.Truncate
import RH.Coefficients.Weights.FireRadius
import RH.Geometry.Approximation.Offers
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.Pi

/-! A fresh row vanishes at low requested degrees after a sufficiently
high Frobenius power. In the complementary range of directions the
other description of X^q − X has exactly the required weight. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open scoped RealInnerProductSpace Classical
namespace UniformDigits.BinomialRead.Columns

variable {q : ℕ} [Fact q.Prime] {L I : Type} [Nonempty L]
    {M : Mask} [Nonempty M.Y] {T : Bose (ZMod q) L I}
    {v : Plane} {C : ℝ} {z : L → ZMod q} {j : M.Y → I}

structure Fits (q : ℕ) (M : Mask) (v : Plane) (C : ℝ) : Prop where
  pos : 0 < C
  neg (i) : (M.head i).b ≤ 0
  paid (y) : 0 ≤ (M.row y).b
  cover (P : Plane) : (∃ i, ⟪v,P⟫ ≤ ⟪(M.head i).site,P⟫ + q*(M.head i).b) ∨
    (⟪v,P⟫ ≤ C ∧ ∀ y, ⟪v,P⟫ ≤ M.row y P)

omit [Nonempty M.Y] in
lemma head_power (k : ℕ) :
    (M.share j (Signal.C z) none : Signal (ZMod q) L I) ^ q^k =
      Signal.C z - ∑ i, Signal.var (j i) ^ q^k := by
  have hz : z ^ q^k = z := funext fun l => ZMod.pow_card_pow (z l)
  rw [Mask.share_none,sub_pow_char_pow,←map_pow,hz,sum_pow_char_pow]

/-- The same intercept works for every iterated power. -/
theorem Fits.powers (h : Fits q M v C) (ap : M.Applied T j (Signal.C z)) (k : ℕ) :
    T.Read (Signal.C z - ∑ i, Signal.var (j i) ^ q^k) (Pair.pl ⟨v,-C⟩) := by
  let X : Signal (ZMod q) L I := M.share j (Signal.C z) none
  let r := Pair.pl ⟨v,0⟩
  let G := finInf fun y => (M.row y).pl
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).one_lt.le
  have row (y : M.Y) : T.Taps (Signal.var (j y)) (M.row y) := ap.sideFacet y none
  have rx : T.Read X (Pair.pl ⟨v,-C⟩) := by
    have a : T.Read X M.headProfile := (ap.tappedShare none).read
    have b : T.Read X ((0:Pair).pl ⊓ G) := by
      rw [show X = Signal.C z - ∑ i, Signal.var (j i) from rfl]
      exact (Read.tap (Taps.center z)).sub (Read.sum fun i _ =>
        (Read.tap (row i)).mono (finInf_le _ i))
    refine (a.sup b).mono (fun P => ?_)
    rw [PL.sup_apply,PL.inf_apply,Mask.headProfile,PL.finSup_apply]
    have t : ⟪v,P⟫ + -C ≤ ⟪v,P⟫ := add_le_of_nonpos_right (neg_nonpos.mpr h.pos.le)
    rcases h.cover P with ⟨i,hi⟩|⟨p,f⟩
    · have weak : (q:ℝ)*(M.head i).b ≤ (M.head i).b :=
        by simpa using mul_le_mul_of_nonpos_right hq (h.neg i)
      have le : ⟪v,P⟫ ≤ (M.head i).pl P := hi.trans (add_le_add le_rfl weak)
      exact le_max_of_le_left ((t.trans le).trans (le_finSup (fun j => (M.head j).pl P) i))
    refine le_max_of_le_right (le_min ?_ ?_)
    · change ⟪v,P⟫ + -C ≤ (0:Pair) P
      rw [Pair.zero_apply];linarith
    change _ ≤ G P
    unfold G
    rw [PL.finInf_apply]
    exact le_finInf fun i => t.trans (f i)
  have diff : T.Read (X^q-X) r := by
    let F := fun i => (Pair.mk (M.head i).site (q*(M.head i).b)).pl
    have a : T.Read (X^q-X) (finSup F) := Read.finSup fun i =>
      Read.tap (((ap.head i).pow q).sub ((ap.head i).lower
        (by simpa using mul_le_mul_of_nonpos_right hq (h.neg i))))
    have b : T.Read (X^q-X) G := by
      have eq : X^q-X = ∑ i, (Signal.var (j i) - Signal.var (j i)^q : Signal (ZMod q) L I) := by
        have hx : X^q = Signal.C z - ∑ i, Signal.var (j i)^q :=
          by simpa [X] using head_power (M:=M) (q:=q) (z:=z) (j:=j) 1
        rw [hx, Finset.sum_sub_distrib]
        unfold X
        rw [Mask.share_none];abel
      rw [eq]
      exact Read.sum fun i _ => (Read.tap ((row i).sub (((row i).pow q).lower
        (le_mul_of_one_le_left (h.paid i) hq)))).mono (finInf_le _ i)
    refine (a.sup b).mono (fun P => ?_)
    have ev : r P = ⟪v,P⟫ := add_zero _
    rw [ev, PL.sup_apply, PL.finSup_apply]
    rcases h.cover P with ⟨i,e⟩|⟨_,e⟩
    · exact le_max_of_le_left (e.trans (le_finSup (fun j => F j P) i))
    unfold G
    rw [PL.finInf_apply]
    exact le_max_of_le_right (le_finInf e)
  rw [←head_power]
  change T.Read (X ^ q^k) _
  induction k with
  | zero => simpa using rx
  | succ k ih =>
    have up := diff.frob q k
    have sm : r.rescale ((q:ℝ)^k)⁻¹ = r := by
      have hp : 0 < (q:ℝ)^k := pow_pos (lt_of_lt_of_le zero_lt_one hq) k
      ext P
      rw [PL.rescale_apply]
      change (⟪v,((q:ℝ)^k)⁻¹ • P⟫+0)/((q:ℝ)^k)⁻¹=⟪v,P⟫+0
      rw [real_inner_smul_right,add_zero,add_zero,mul_div_cancel_left₀ _ (inv_ne_zero hp.ne')]
    rw [sm,sub_pow_char_pow,←pow_mul,←pow_succ'] at up
    have atC : (Pair.mk v (-C)).pl ≤ r :=
      fun P => add_le_add le_rfl (neg_nonpos.mpr h.pos.le)
    simpa only [sub_add_cancel] using (up.mono atC).add_same ih

omit [Nonempty L] in
lemma read_no_charge {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod q)) [Finite L] [Finite I]
    {s : Signal (ZMod q) L I} {t : ℝ} (ht : 0<t)
    (r : T.Read s (Pair.pl ⟨v,-C⟩)) {D : ℝ} (hc : C < D) :
    J.toFamily.bose (RingHom.id (ZMod q)) t (T.addTap ⟨v,-D⟩ s) ≤
      J.toFamily.bose (RingHom.id (ZMod q)) t T := by
  have pos : -D < (Pair.pl ⟨v,-C⟩) 0 := by simpa using neg_lt_neg hc
  have h := fire_tap J.toFamily (RingHom.id (ZMod q)) (trivAV_ultra _) J.calibrated
    trivAV_le_one ht T ⟨v,-D⟩ r pos
  have le : (Pair.mk v (-D)).pl ≤ (Pair.mk v (-C)).pl :=
    fun _ => add_le_add le_rfl (neg_le_neg hc.le)
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr le),Flat.quote_zero ht,value_zero,add_zero] at h
  exact h

theorem Fits.copy {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod q)) [Finite L] [Finite I]
    (h : Fits q M v C) (ap : M.Applied T j (Signal.C z)) {t : ℝ} (ht : 0<t) :
    J.toFamily.bose (RingHom.id (ZMod q)) t (T.setLabel (T.label ⊔ View.copy v z)) ≤
      J.toFamily.bose (RingHom.id (ZMod q)) t T + value G (2*C*(q-1 : ℕ)/t) := by
  have hc := J.toFamily.local_copy (trivAV_ultra _) (RingHom.id (ZMod q)) trivAV_le_one T ht z
    Finset.univ (fun i => Finset.mem_univ _) v (A:=2*C) (mul_nonneg two_pos.le h.pos.le)
  rw [Finset.card_univ,ZMod.card] at hc
  refine hc.trans (add_le_add_left (truncated T J j _ _ ?_) _)
  intro k
  exact read_no_charge J ht (h.powers ap k) (by linarith only [h.pos])

end UniformDigits.BinomialRead.Columns
end
