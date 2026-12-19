module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Splitting.SplitOperation

public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Recovery.Splitting.Wall
public import RH.Digits.Recovery.Splitting.Basic
public import RH.Geometry.Width.Cell
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Holds
public import RH.Digits.Recovery.Circuits.Defs
import RH.Digits.Recovery.Geometry.ExactTips

public import RH.Digits.Recovery.Splitting.Pad
import RH.Digits.Labels.MaskConvexity
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Labels.Holds
import RH.Digits.Labels.Cell
import RH.Geometry.Width.Width
import RH.Geometry.Width.Generate
import RH.Digits.Recovery.Circuits.Ops

/-!
# The binary split

As in the exact split lemma. Fix a lattice pad with efficient alphabets.
Copy the new label on old sites and the first two tips. On the old cell
we can subtract to read the difference. Only the opposite two tips need it.

The split records its exact geometric bounds. Each later finite test
derives the needed price inequality directly from these bounds.
-/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth
open scoped Classical

variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Finset Plane)

/-! ## The gadget -/

/-- The second piece is the exact difference in the integer ring. -/
private def gadget : View Plane (E × P.G) :=
  View.copies A Prod.snd ⊔
    View.copies B (fun z => x z.1 - P.rep z.2)

/-! ## Numerics -/

/-- Total width error times log alphabets, charging log alphabet slack
only on the width difference from the old cell. -/
private lemma combine (q : 10000 ≤ Q)
    {c : ℝ} (hc : c ≤ log (Nat.card P.G) + 1 / Q ^ 496)
    (u a b j : ℝ) (hub : u ≤ b)
    (cost : b - u ≤ 8 * Q ^ 210)
    (defect : a + b - u - j ≤ 18 / Q ^ 190) :
    a * log (Nat.card P.G) + (b - u) * c ≤
      j * log (Nat.card P.G) + 1 / Q ^ 160 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  let g := log (Nat.card P.G)
  have g0 : 0 ≤ g := log_nonneg (by exact_mod_cast (Nat.card_pos (α := P.G)))
  rw [← sub_le_iff_le_add']
  calc
    _ = (a + b - u - j) * g + (b - u) * (c - g) := by dsimp [g]; ring
    _ ≤ (18 / Q ^ 190) * Q ^ 6 + (8 * Q ^ 210) * (1 / Q ^ 496) := by
      apply add_le_add (mul_le_mul defect P.log_G g0 (by positivity))
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hc)
        (sub_nonneg.mpr hub)).trans
          (mul_le_mul_of_nonneg_right cost (by positivity))
    _ = 18 / Q ^ 184 + 8 / Q ^ 286 := by field_simp
    _ ≤ 18 / Q ^ 161 + 8 / Q ^ 161 := by gcongr <;> decide
    _ ≤ 1 / Q ^ 160 := by
      rw [← add_div]
      field_simp
      linarith

variable [Finite E] [Nonempty E]

/-- Count only differences from the finite input table. -/
private lemma log_attained (fit : ∀ e g, x e - P.rep g ∈ P.box) :
    log (Nat.card (Set.range fun z : E × P.G => x z.1 - P.rep z.2)) ≤
      log (Nat.card P.G) + 1 / Q ^ 496 := by
  let y (z : E × P.G) := x z.1 - P.rep z.2
  have hs : Set.range y ⊆ P.box := by
    rintro _ ⟨z, rfl⟩
    exact fit _ _
  have hc := Nat.card_le_card_of_injective _ (Set.inclusion_injective hs)
  exact (log_le_log (by exact_mod_cast (Nat.card_pos (α := Set.range y)))
    (Nat.cast_le.mpr hc)).trans P.log_box

/-! ## Birth -/

/-- Record a single split and its grid coordinates. -/
private lemma split_cost {S : State} (x : S.E → 𝓞 K) (A B : Finset Plane)
    (hp : Pad.Prints K P x) {a : ℚ} (scale : (a:ℝ) = Q)
    (ha : ExactSites.Printed A) (hb : ExactSites.Printed B)
    (q : 10000 ≤ Q) (U : Cell) (hu : U ≤ Cell.hull A) (hx : S.center.HoldsOn U x)
    (fit : ∀ e g, x e - P.rep g ∈ P.box)
    (cost : (U ⊔ Cell.hull B).width - U.width ≤ 8 * Q ^ 210)
    (defect : (Cell.hull A).width + (U ⊔ Cell.hull B).width - U.width -
      (Cell.hull (A ∪ B)).width ≤ 18 / Q ^ 190) :
    Born (.fresh S (gadget P x A B)) (1/Q^160) := by
  constructor
  · exact .split P S x A B q U hu hx fit cost defect
  · intro X s f prev
    obtain ⟨p,ok⟩ := IntegerPad.one prev scale P x hp ha hb
    exact ⟨[p],ok⟩

/-- Uniform availability of binary splits beyond a constant depending on
the number field. -/
public theorem binary_keyed (K : Type) [Field K] [NumberField K] [IntegralChart K] {U : ℕ}
    (hU : widthCoordCost K ≤ U) :
    ∀ Q ≥ (fieldCut K U:ℝ), (∃ b : ℚ, (b:ℝ) = Q) → ∀ v : Plane, v ≠ 0 → ExactSites.Rational v →
      IntegerPad.StrongBinary K Q v := by
  intro Q hQ exactQ v hv exactV S U' sites hs listed x h h0 h4 wx hx
  have q : 10000 ≤ Q := le_trans (by exact_mod_cast fieldCut_lower K U) hQ
  obtain ⟨P,fit,record,key⟩ := pads_keyed K hU Q hQ exactQ h0 h4 x wx
  let A := sites ∪ tips Q v
  let B := tips Q (-v)
  have ha : Cell.hull A = U' ⊔ wall Q v := by rw [show A = sites ∪ tips Q v from rfl,Cell.hull_union,hs,hull_tips]
  have hb : Cell.hull B = wall Q (-v) := hull_tips ..
  have hu : U' ≤ Cell.hull A := le_sup_left.trans ha.ge
  let G := gadget P x A B
  have paid : Born (.fresh S G) (1 / Q ^ 160) := by
    have q1 : 1 ≤ Q := by linarith
    obtain ⟨b,eqb⟩ := exactQ
    have hl : ExactSites.Printed A := listed.union (by rw [← eqb]; exact exactV.tips b)
    have hr : ExactSites.Printed B := by unfold B; rw [← eqb]; exact exactV.neg.tips b
    refine split_cost P x A B record eqb hl hr q U' hu hx fit ?_ ?_
    · rw [hb]
      exact wall_width q1 (neg_ne_zero.mpr hv) U'
    · rw [Cell.hull_union A B,ha,hb]
      have e : (U' ⊔ wall Q v) ⊔ wall Q (-v) = (U' ⊔ wall Q v) ⊔ (U' ⊔ wall Q (-v)) := by
        rw [← sup_assoc, sup_eq_left.mpr le_sup_left]
      rw [e]
      exact (wall_defect (zero_lt_one.trans_le q1) hv U').trans (by gcongr; norm_num)
  let a (z : S.E × P.G) := P.rep z.2
  let b (z : S.E × P.G) := x z.1 - P.rep z.2
  have hA : (S.fresh G).center.HoldsOn ↑(U' ⊔ wall Q v) a := by
    rw [← ha]
    exact View.holdsOn_hull_iff.mpr fun _ h =>
      View.Holds.actual fun _ _ hz => congrArg P.rep (hz.1.2.1 h)
  have hB : (S.fresh G).center.HoldsOn ↑(U' ⊔ wall Q (-v)) b := by
    rw [← hb]
    have hX : (S.fresh G).center.HoldsOn U' (fun z => x z.1) := hx.pull (Hom.fresh S G).map
    exact View.holdsOn_sup_iff.mpr ⟨hX.map₂ (hA.subset (show U' ≤ U' ⊔ wall Q v from le_sup_left)) (· - ·),
      View.holdsOn_hull_iff.mpr fun _ h => View.Holds.actual fun _ _ hz => hz.1.2.2 h⟩
  refine ⟨S.fresh G, .fresh S G, paid,
    (fun z => (a z, b z)), ?_, ?_⟩
  · intro T f
    exact ⟨fun _ => add_sub_cancel _ _, hA.pull f.map, hB.pull f.map,
      fun _ => P.rep_width _, fun _ => P.sub_width (wx _) _⟩
  · intro c w l scale coord same X d u sig old reads
    refine IntegerPad.gate_ok d old sig x reads P record key scale
      (L:=l ∪ ExactSites.tips c w) (R:=ExactSites.tips c (-w))
      (A:=A) (B:=B) ?_ ?_
    · rw [Finset.image_union,same,ExactSites.tips_spec,coord,scale]
    · rw [ExactSites.tips_spec,ExactSites.point_neg,coord,scale]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
