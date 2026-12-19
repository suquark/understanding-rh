module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Digits.Labels.Cell

public import RH.Digits.Corrections.Expansion.Statement
import RH.Digits.Corrections.Expansion.Chunks
import RH.Digits.Corrections.Expansion.Expansion
import RH.Digits.Comparison.LowBudget
import RH.Digits.Comparison.Charge
import RH.Digits.Labels.CenteredPrice
import RH.Geometry.Width.Width
import RH.Primes.Bands.BandOps
import RH.Digits.Arithmetic.Residue
import RH.Tactics.Scl

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

private lemma lowOK {X Bit K E : Type} [Fintype X] [Fintype Bit] [Field K] [NumberField K]
    {Q : DigitPrime K} {V : View Plane E} {p : Params} {C u n : ℕ}
    (hu : p.B ^ 500 ≤ u) (hu' : u ≤ p.m)
    (hM : p.M ≤ (p.m : ℝ) ^ C)
    (hX : Fintype.card X ≤ p.m ^ C) (hBit : Fintype.card Bit ≤ p.B ^ 3)
    {U : X → Cell}
    (hwall : ∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
      ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P)
    (L : Idx X n Bit p → Low Q E)
    (hh : ∀ k, (L k).h ≤ (p.B : ℝ) ^ 403)
    (hv : ∀ k, (L k).v = p.V)
    (hc : ∀ k, (L k).cell = U k.1)
    (hs : ∀ k, (L k).s⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u)
    (hS : ∀ k, (L k).S.card = 1)
    (hholds : ∀ k, V.center.HoldsOn (L k).cell (L k).x) :
    LowOK V n L (p.m * (u : ℝ) ^ 10) ((p.m : ℝ) ^ (100 * (C + 1))) where
  holds := hholds
  budget := by
    have hz : 2 * p.V ≤ p.Z := by scl unfold [Params.V, Params.Z] only [p.lower]
    -- Group the costs by (lane, bit, chunk). For fixed such indices, each
    -- direction contributes for at most two entries by overlap. Summing
    -- these bounds loses only a further ≤ n * B^4 factor.
    have bound (j) : ∑ a, (L (a, j)).budget ≤ (2 : ℕ) * ((p.m * (u : ℝ) ^ 2) * 2) := by
      refine Low.sum_budget_le _ ?_ (by positivity) (fun a => ?_)
      · intro P
        obtain ⟨t, ht, hw⟩ := hwall P
        refine ⟨t, ht, fun a ha => ?_⟩
        rw [hv, hc]
        exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (hw a ha)
      · scl only [p.lower, hu, hh (a, j), hs (a, j), (L (a, j)).s_pos]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    scl only [p.lower, hu, hBit]
  card := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    scl only [p.lower, hX, hBit]
  v_le k := by rw [hv]; scl unfold [Params.V] only [p.lower, hM]
  inv_s_le k := by scl only [p.lower, hu', hs k]
  card_S_le k := by rw [hS]; scl only [p.lower]

/-! ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

private def pads (Q : DigitPrime K) {I : Type} [Finite I] (sites : I → Finset Plane) :
    View Plane (I → ZMod Q.q) :=
  View.pi (fun i => View.copies (sites i) id)

-- If the residue recovers the pad coordinate, putting in low copies
-- is simply tensoring with the enhanced pad view instead.
private lemma pads_withLows {I E : Type} [Finite I] {Q : DigitPrime K} (V : View Plane E)
    (L : I → Low Q (E × (I → ZMod Q.q)))
    (points : I → Finset Plane) (hr : ∀ k e, (L k).res e = e.2 k) :
    (V.prod (pads Q (fun k => (points k)))).withLows L =
      V.prod (pads Q (fun k => insert (L k).dest (points k))) := by
  ext
  simp only [pads, View.rel_withLows, View.rel_prod, View.rel_pi,
    View.rel_copies, id_eq, hr, Finset.mem_insert,
    or_imp, forall_and, and_assoc]
  exact and_congr_right fun _ => and_comm

/-! ### Width-cost estimates -/

variable {p : Params} {Q : DigitPrime K}

private def height (Q : DigitPrime K) (p : Params) : ℝ := (p.B : ℝ) ^ 2 + p.r * Q.c

private lemma low_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B)
    {b : 𝓞 K} (hb : b = 0 ∨ b = 1) (x : ZMod Q.q) :
    WidthLE (Q.β p.r * b + Q.repOne x) (height Q p) := by
  have wb : WidthLE b 0 := by
    rcases hb with rfl | rfl
    · exact .zero
    · exact .one
  refine ((Q.width_β p.r).mul wb).add_of_le (Q.width_repOne x) ?_
  scl unfold [height] only [hq, p.lower, Q.c_pos]

private lemma pad_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) (x : ZMod Q.q) :
    WidthLE (Q.repOne x) ((p.B : ℝ) ^ 2) :=
  (Q.width_repOne x).mono (by scl only [hq, p.lower])

private lemma basic_bounds (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) {u : ℕ} (hu : p.B ^ 500 ≤ u) :
    0 < p.V ∧ 0 < (u : ℝ) ∧ 0 < p.r ∧
    p.r * Q.c ≤ (p.B : ℝ) ^ 402 ∧ 0 ≤ height Q p ∧ height Q p ≤ (p.B : ℝ) ^ 403 := by
  scl unfold [height, Params.V, Params.r] only [hq, p.lower, hu, Q.c_pos]

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
