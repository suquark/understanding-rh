module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Coefficients.Masks.Integrable

public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Coefficients.Masks.ProofTap
import RH.Coefficients.Masks.Read

/-!
# The mask theorem

The side profiles and the potential `baseAt` enter the two
comparisons `Cook.upper` and `Cook.stationary_lower`.

* For the upper bound, pay for adding side rows using the
  scalar formula; then add the head taps.
* For the lower bound we have to know that the independent
  dummy system costs at least the dummy quote. We use
  a single system of columns. Its potential is indexed by the set
  of rows still missing head taps. The increase of the potential
  pays exactly for adding the next row of taps.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose

namespace BoseInsertion.Setup

variable {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
  (M : Mask)

/-! ### Side costs -/

lemma side_taps (y : M.Y) : TopTap (M.sideFacet y) (M.row y) := by
  refine ⟨⟨none,rfl⟩,?_⟩
  rintro (_|j)
  · exact .refl _
  · exact .inr (M.side_lt y j)

def facets (j : Σ y, Option (M.J y)) : Pair :=
  M.sideFacet j.1 j.2

lemma excess (a b : ℝ) : (a - b)⁺ = a - (a ⊓ b) := by
  rw [posPart_def, sub_inf, sub_self, sup_comm]

/-! ### Potential for the rows still missing the head taps -/

-- Remainder of the uncharged rows. The mask and the index type never change.
def floorAt (u : Finset M.Y) := finInf fun i : Option u =>
  i.elim M.headProfile (fun x => M.sideProfile x.val)

lemma floor_iff (u : Finset M.Y) (g : PL) :
    g ≤ floorAt M u ↔ g ≤ M.headProfile ∧ ∀ x ∈ u, g ≤ M.sideProfile x := by
  simp only [floorAt, le_finInf_iff, Option.forall, Subtype.forall, Option.elim]

lemma floor_empty : floorAt M ∅ = M.headProfile := by
  apply eq_of_forall_le_iff
  simp [floor_iff]

lemma floor_full : floorAt M Finset.univ = M.profile := by
  apply eq_of_forall_le_iff
  simp [floor_iff, Mask.profile, le_finInf_iff, Option.forall, Mask.clause]

lemma floor_insert [DecidableEq M.Y] (u : Finset M.Y) (y : M.Y) :
    floorAt M (insert y u) = M.sideProfile y ⊓ floorAt M u := by
  apply eq_of_forall_le_iff
  simp [floor_iff, le_inf_iff, and_left_comm]

def baseAt (u : Finset M.Y) : PL :=
  (∑ y, ((M.sideProfile y ⊔ M.headProfile) - (M.row y).pl)) -
  (∑ y ∈ u, (M.headProfile - M.sideProfile y)⁺) +
    (M.headProfile - floorAt M u)

lemma base_eval (u : Finset M.Y) (p : Plane) :
    baseAt M u p =
      (∑ y, (max (M.sideProfile y p) (M.headProfile p) - M.row y p)) -
      (∑ y ∈ u, (M.headProfile p - M.sideProfile y p)⁺) +
        (M.headProfile p - floorAt M u p) := by
  simp only [baseAt,PL.add_apply,PL.sum_apply,PL.sub_apply,PL.sup_apply,Pair.pl_apply]
  rfl

lemma base_full : baseAt M Finset.univ = M.dummyProfile := by
  apply PL.ext
  intro p
  simp only [base_eval, floor_full, Mask.dummyProfile_apply, ← Finset.sum_sub_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [posPart_def]
  rcases le_total (M.sideProfile y p) (M.headProfile p) with h|h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; abel
  · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]; abel

lemma base_step [DecidableEq M.Y] {u : Finset M.Y} {y : M.Y} (hy : y ∉ u) (p : Plane) :
    baseAt M u p = baseAt M (insert y u) p +
    (M.headProfile p - (M.sideProfile y ⊔ floorAt M u) p)⁺ := by
  have hh := ((floor_iff M u _).mp le_rfl).1 p
  rw [base_eval, base_eval, Finset.sum_insert hy, floor_insert, PL.inf_apply, PL.sup_apply]
  simp only [posPart_def]
  rcases le_total (M.sideProfile y p) (floorAt M u p) with h|h
  · rw [min_eq_left h, max_eq_right h, max_eq_left (sub_nonneg.mpr hh),
      max_eq_left (sub_nonneg.mpr (h.trans hh))]
    abel
  · rw [min_eq_right h, max_eq_left h]
    abel

def columns (y : M.Y) := Sum.elim (M.sideFacet y) M.head

/-- Mask tap coefficients on the side variables. -/
def coeff : M.Tap → M.Y → R :=
  Sum.elim (fun _ _ => -1) (fun p => coord p.1)

omit [Finite L] [Finite X] in
lemma mask_tapSig (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    M.tapSig j z i =
      Signal.lin (coeff M i) (fun y => Signal.var (j y)) +
        Sum.elim (fun _ => z) (fun _ => 0) i := by
  cases i
  · simp [Mask.tapSig, coeff, Signal.lin, sub_eq_neg_add]
  · simp [Mask.tapSig, coeff]

end BoseInsertion.Setup

end OAI.NumberTheory.ExtendedRiemannHypothesis
