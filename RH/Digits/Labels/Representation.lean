module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Labels.Mask
import RH.Geometry.Integration.Angle
import RH.Geometry.Width.Generate

/-!
# Representing profiles by finite lists of sites

Retain the slope of every affine leaf. Concatenate the lists at each minimum.
At each maximum take unions indexed by the product of the lists.
The discarded intercepts have bounded effect, hence zero effect on a
positively homogeneous profile. The list itself gives a convex correction.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

open ArcCost OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

section mass
variable (f g : Profile)

lemma angular_eval : Has f f.mass := measure_pl f.toPL

theorem mass_mono : Monotone mass :=
  fun f g h => f.angular_eval.compare g.angular_eval h

theorem mass_add : (f + g).mass = f.mass + g.mass :=
  (f.angular_eval.add g.angular_eval).value

theorem mass_sup_add_mass_inf :
    (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, ← mass_add]
  congr 1
  ext
  exact max_add_min ..

end mass

section span

theorem span_union (s t : Finset Plane) : span (s ∪ t) = span s ⊔ span t := by
  rw [span, Cell.hull_union, Cell.profile_sup]
  rfl

@[simp]
theorem span_insert_zero (s : Finset Plane) : span (insert 0 s) = span s := by
  rw [span, Cell.hull_insert, Cell.seg_zero, sup_eq_right.mpr (Cell.zero_le _)]
  rfl

theorem span_add {s t : Finset Plane} (hs : 0 ∈ s) (ht : 0 ∈ t) :
    span (s + t) = span s + span t := by
  rw [span, Cell.hull_add s t hs ht, Cell.profile_add]
  rfl

theorem span_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    span (s.image (a • ·)) = (span s).scale a := by
  rw [span, Cell.hull_image_smul, Cell.profile_smul _ ha]
  rfl

end span

section masks
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
variable (s : ι → Finset Plane) (t : κ → Finset Plane)

theorem mask_sumElim :
    mask (Sum.elim s t) = mask s ⊓ mask t := by
  apply eq_of_forall_le_iff
  intro
  simp [le_mask]

theorem mask_comp (i : κ → ι) (hi : Function.Surjective i) :
    mask (s ∘ i) = mask s := by
  apply eq_of_forall_le_iff
  intro
  rw [le_mask, le_mask]
  symm
  exact hi.forall

theorem mask_transform_apply (u : ι → Finset Plane) (p : Plane)
    (F : ℝ → ℝ) (hF : Monotone F) (hu : ∀ i, span (u i) p = F (span (s i) p)) :
    mask u p = F (mask s p) := by
  obtain ⟨j, hj⟩ := exists_mask_eq s p
  refine le_antisymm ((mask_le _ j p).trans ?_) ((le_mask_apply _).mpr fun i => ?_)
  · simp [hu, hj]
  · rw [hu]
    exact hF (mask_le s i p)

theorem mask_union_span (x : Finset Plane) :
    mask (fun i => s i ∪ x) = mask s ⊔ span x := by
  ext p
  exact mask_transform_apply s _ p (max · (span x p))
    (fun _ _ h => max_le_max h le_rfl) (by simp [span_union])

theorem mask_union :
    mask (fun i : ι × κ => s i.1 ∪ t i.2) = mask s ⊔ mask t := by
  ext p
  obtain ⟨i, hi⟩ := exists_mask_eq s p
  obtain ⟨j, hj⟩ := exists_mask_eq t p
  refine le_antisymm ((mask_le _ (i, j) p).trans ?_) ((le_mask_apply _).mpr fun k => ?_)
  · simp [span_union, hi, hj]
  · rw [span_union]
    exact max_le_max (mask_le s k.1 p) (mask_le t k.2 p)

theorem mask_image_smul {a : ℝ} (ha : 0 ≤ a) :
    mask (fun i => (s i).image (a • ·)) = (mask s).scale a := by
  ext p
  rw [scale_apply _ ha]
  exact mask_transform_apply s _ p (a * ·) (fun _ _ h => mul_le_mul_of_nonneg_left h ha)
    (by simp [span_image_smul _ ha, scale_apply _ ha])

end masks

section Shifts
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Finset Plane)

/-- Choose a point from each of the sets indexed by u, allowing 0, then add. -/
def sums (u : Finset ι) : Finset Plane := ∑ i ∈ u, insert 0 (s i)

omit [Fintype ι] in
lemma sums_zero (u : Finset ι) : 0 ∈ sums s u := by
  induction u using Finset.induction with
  | empty => simp [sums]
  | insert i u hi ih =>
    rw [sums, Finset.sum_insert hi]
    exact Finset.mem_add.mpr ⟨0, Finset.mem_insert_self .., 0, ih, zero_add _⟩

omit [Fintype ι] in
lemma span_sums (u : Finset ι) (P : Plane) :
    span (sums s u) P = ∑ i ∈ u, span (s i) P := by
  induction u using Finset.induction with
  | empty =>
    have h : sums s ∅ = insert 0 ∅ := by rw [sums, Finset.sum_empty]; rfl
    rw [h, span_insert_zero, span_empty, zero_apply, Finset.sum_empty]
  | insert i u hi ih =>
    rw [sums, Finset.sum_insert hi, ← sums, span_add (Finset.mem_insert_self (0 : Plane) (s i)) (sums_zero s u),
      add_apply, span_insert_zero, ih, Finset.sum_insert hi]

/-- For each index, omit it from the sum, then take the union. -/
def omitSums : Finset Plane := Finset.univ.biUnion fun i => sums s (Finset.univ.erase i)

lemma mask_plus_omit [Nonempty ι] :
    mask s + span (omitSums s) = span (sums s Finset.univ) := by
  ext P
  rw [add_apply, span_sums]
  have eq (i : ι) :
      span (s i) P + span (sums s (Finset.univ.erase i)) P =
        ∑ j, span (s j) P := by
    rw [span_sums, Finset.add_sum_erase Finset.univ (fun j => span (s j) P) (Finset.mem_univ i)]
  obtain ⟨k,hk⟩ := exists_mask_eq s P
  apply le_antisymm
  · rw [← eq k, ← hk, add_le_add_iff_left]
    apply (Cell.support_hull_le _).mpr
    refine ⟨(span _).apply_nonneg _, ?_⟩
    intro a ha
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
    have h : span (sums s (Finset.univ.erase i)) P ≤ span (sums s (Finset.univ.erase k)) P := by
      linarith only [eq i, eq k, mask_le s i P, hk]
    exact ((Cell.hull _).inner_le_support (Cell.mem_hull hi) P).trans h
  · rw [← eq k, hk]
    have hh : sums s (Finset.univ.erase k) ⊆ omitSums s :=
      fun a ha => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ha⟩
    exact add_le_add le_rfl (span_mono hh P)

end Shifts

end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
