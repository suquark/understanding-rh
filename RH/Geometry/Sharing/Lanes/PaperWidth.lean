-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Models.PaperTriangle
public import RH.Geometry.Width.Axis
import all RH.Prices.Joint.Relay

/-! Diagonal prices from a bound on their increments and the wire prices. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Width
open Flat.Cap
variable {K : Type} [Field K]

/-- The sole estimate on shared indices used below. The row records bits
and the tolerance is in natural units. -/
def Gain (G : Filter (Obj K Plane → ℝ)) (A : Type) [Finite A] : Prop :=
  ∀ {s t : Finset Plane}, s.Nonempty → s ⊆ t → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ p in G, (p (tag K t A) - p (tag K s A)) * log 2 ≤
      (Flat.width t - Flat.width s) * log (Nat.card A) + δ

/-- The excess of the hull over a sufficiently long segment can be made
arbitrarily small. This estimate uses only the planar width. -/
private lemma long_segment (s : Finset Plane) {ε : ℝ} (he : 0 < ε) :
    ∃ z w : Plane, Flat.width (insert w (insert z s)) ≤ dist w z + ε := by
  let B := ∑ x ∈ s, ‖x - (0 : Plane)‖ ^ 2
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let R := (B+1)/ε
  have hr : 0 < R := by unfold R; positivity
  let v := R • axis
  have hv : ‖v‖ = R := by rw [norm_smul, norm_axis, Real.norm_of_nonneg hr.le, mul_one]
  refine ⟨0+v,0-v,?_⟩
  rw [← sub_le_iff_le_add', ← mul_le_mul_iff_right₀ (mul_pos two_pos (hv.symm ▸ hr : 0 < ‖v‖))]
  refine (Envelope.finite_excess s 0 v).trans ?_
  rw [hv]
  change B ≤ 2 * R * ε
  have h : R * ε = B + 1 := div_mul_cancel₀ _ he.ne'
  linarith only [h,hb]

variable (A : Type) [Finite A] [Nonempty A]
variable {G : Filter (Obj K Plane → ℝ)} (r : Reading G) (gain : Gain G A)
include r gain

lemma upper (s : Finset Plane) (hs : s.Nonempty) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in G, p (tag K s A) * log 2 ≤ Flat.width s * log (Nat.card A) + δ := by
  obtain ⟨o,ho⟩ := hs
  have take : (Raw.edge K o o A).obj.Res (tag K {o} A) := by
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨⟨y,hy⟩,rfl⟩
    simp only [Finset.mem_singleton] at hy
    subst y
    exact ⟨false,rfl⟩
  filter_upwards [r.res take, r.wire o o A (half_pos hd),
    gain (Finset.singleton_nonempty o) (Finset.singleton_subset_iff.mpr ho) (half_pos hd)]
    with p h w g
  rw [show Flat.width {o} = 0 by simpa using width_pair o o] at g
  rw [dist_self] at w
  linarith only [(abs_le.mp w).2, g, mul_le_mul_of_nonneg_right h (show 0 ≤ log 2 by positivity)]

lemma lower (s : Finset Plane) (hs : s.Nonempty) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in G, Flat.width s * log (Nat.card A) ≤ p (tag K s A) * log 2 + δ := by
  let L := log (Nat.card A)
  have nn : 0 ≤ L := log_nonneg (by exact_mod_cast (Nat.card_pos (α := A)))
  let ε := (δ/3)/(1+L)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1+L) = δ/3 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z,w,hu⟩ := long_segment s he
  let t := insert w (insert z s)
  have sub : s ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have take : (tag K t A).Res (Raw.edge K w z A).obj := by
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨i,rfl⟩
    cases i
    · exact ⟨⟨w,Finset.mem_insert_self ..⟩,rfl⟩
    · exact ⟨⟨z,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩,rfl⟩
  have d : 0 < δ/3 := by positivity
  filter_upwards [gain hs sub d, r.res take, r.wire w z A d] with p g h e
  change Flat.width t ≤ dist w z + ε at hu
  unfold L at hm nn
  linarith only [he, hm, g, (abs_le.mp e).1, mul_le_mul_of_nonneg_right hu nn,
    mul_le_mul_of_nonneg_right h (show 0 ≤ log 2 by positivity)]
end Certified.Watch.Width
end
