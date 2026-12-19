module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Lower.Bank
public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Recovery.Splitting.Wall
public import RH.Digits.Recovery.Circuits.Defs
import RH.Digits.Recovery.Lower.Bank
import RH.Geometry.Width.Generate
import Mathlib.NumberTheory.NumberField.Basic
import RH.Digits.Labels.Holds
import RH.Geometry.Width.Cell
import RH.Digits.Recovery.Splitting.Binary
import RH.Tactics.Scl
import RH.Digits.Arithmetic.Width
import RH.Digits.Recovery.Circuits.Square

/-!
# Sector geometry for a high seed

Use both normal directions to locate the retained integer. The only discarded
difference has small support in momentum space. Once multiplied by the anchor,
it misses every output endpoint by the slope gap.
-/

noncomputable section

/-!
## Two oriented lines suffice

The two strict inequalities already imply a positive first coordinate.
Consequently no separate cut on the vertical axis is needed.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

private def line (a : ℝ) : Plane :=
  EuclideanSpace.single 1 1 - a • EuclideanSpace.single 0 1

private lemma line_ne (a : ℝ) : line a ≠ 0 := by
  intro h
  simpa [line] using congrArg (fun z : Plane => z 1) h

private lemma inside_lines {I : ClockSector} {P : Plane} :
    I.interior P ↔ 0 < ⟪line I.lo,P⟫ ∧ 0 < ⟪-line I.hi,P⟫ := by
  simp only [line, inner_neg_left, inner_sub_left, EuclideanSpace.inner_single_left,
    real_inner_smul_left, map_one, one_mul]
  constructor
  · rintro ⟨hp,hl,hr⟩
    constructor <;> linarith only [(lt_div_iff₀ hp).mp hl,(div_lt_iff₀ hp).mp hr]
  · rintro ⟨hl,hr⟩
    have h : 0 < P 0 := by
      by_contra! hh
      linarith only [hl, hr, mul_le_mul_of_nonpos_right I.sep.le hh]
    exact ⟨h,(lt_div_iff₀ h).mpr (by linarith),(div_lt_iff₀ h).mpr (by linarith)⟩

private def patch (I : ClockSector) (U : Cell) (B : ℝ) : Cell :=
  (U ⊔ Fan.wall B (line I.lo)) ⊔ Fan.wall B (-line I.hi)

open scoped Classical in
private def cornerSites (I : ClockSector) (s : Finset Plane) (B : ℝ) : Finset Plane :=
  (s ∪ Fan.tips B (line I.lo)) ∪ Fan.tips B (-line I.hi)

private lemma hull_corner (I : ClockSector) (s : Finset Plane) (B : ℝ) :
    Cell.hull (cornerSites I s B) = patch I (Cell.hull s) B := by
  rw [cornerSites, Cell.hull_union, Cell.hull_union, Fan.hull_tips, Fan.hull_tips, patch]

private lemma patch_wall {I : ClockSector} {U : Cell} {B : ℝ} (hB : 1 ≤ B) (P : Plane)
    (hp : ¬ I.interior P) : B * ‖P‖ ≤ (patch I U B).support P := by
  rw [inside_lines] at hp
  by_cases hl : 0 < ⟪line I.lo,P⟫
  · exact (Fan.wall_support hB (neg_ne_zero.mpr (line_ne I.hi))
      (le_of_not_gt (fun hr => hp ⟨hl,hr⟩))).trans (Cell.support_mono le_sup_right P)
  · exact (Fan.wall_support hB (line_ne I.lo) (le_of_not_gt hl)).trans
      (Cell.support_mono (le_sup_right.trans le_sup_left) P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor

variable {q M : ℝ} {Ix Iy Iw : ClockSector}

theorem gap (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {a : ℝ} (ha : a ∈ Set.Icc Iw.lo Iw.hi) :
    500 ≤ M ^ 2 * (Iy.lo - a) := by
  have mp : 0 < M := by linarith
  have gp : 0 < Iy.lo - Ix.hi := lt_of_lt_of_le (by positivity) t.mg
  have h : (1 / (2 * q)) * (Iy.lo - Ix.hi) ≤ Iy.lo - a := by
    linarith [(div_le_iff₀ gp).mp (t.fw a ha).2]
  scl only [hq, hM, h, t.mg]

theorem small (h : Iy.MBound M) (hm : 1000 ≤ M) (A : Plane) :
    M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 * (M ^ 10 * ‖A‖) := by
  have ha (i : Fin 2) : |A i| ≤ ‖A‖ := by
    simpa using PiLp.norm_apply_le A i
  have hy : |Iy.lo| ≤ M := abs_le.mpr ⟨h.1, Iy.sep.le.trans h.2⟩
  scl only [hm, norm_nonneg A, hy, ha 0, ha 1]

/-- An endpoint in the open sector cannot be the sum of a momentum of norm at most
`M ^ (-10)` (discarded piece) and one which either has comparably small norm or lies in
the anchor's open sector. -/
theorem separate (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {A B : Plane} (hA : M ^ 10 * ‖A‖ ≤ 1)
    (hB : ¬ Iy.interior B → M ^ 10 * ‖B‖ ≤ 1)
    (hs : 0.9 ≤ (A + B) 0) :
    ¬ Iw.interior (A + B) := by
  intro hi
  have m1 : 1000 ≤ M := by linarith
  have ha : M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 := by
    linarith only [small t.My m1 A, hA]
  have hb : M ^ 2 * (Iy.lo * B 0 - B 1) ≤ 2 := by
    by_cases hy : Iy.interior B
    · have : Iy.lo * B 0 - B 1 ≤ 0 := sub_nonpos.mpr ((lt_div_iff₀ hy.1).mp hy.2.1).le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (by norm_num)
    · linarith only [small t.My m1 B, hB hy]
  have gap := t.gap hq hM (Set.Ioo_subset_Icc_self hi.2)
  have : 450 ≤ M ^ 2 * (Iy.lo * (A + B) 0 - (A + B) 1) := calc
    450 = 500 * (0.9 : ℝ) := by norm_num
    _ ≤ _ * _ := mul_le_mul gap hs (by norm_num) ((by norm_num : (0 : ℝ) ≤ 500).trans gap)
    _ = _ := by rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hi.1.ne']
  simp only [PiLp.add_apply] at this
  linarith only [ha, hb, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
