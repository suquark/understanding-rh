module
public import RH.Digits.Residues.Propagation.UScale
import RH.Coefficients.Masks.Affine
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
variable {J} {T : View Plane E}

theorem costs_mix
    {X : Batch q E} {f : PL}
    {i : Type} [Finite i] (x : E → i → ZMod q)
    {b c u v : ℝ} {B C : Ω → ℝ} (hb : 0 < b) (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (hB : bound J T (X ∪ singleBand x (b • f)) B)
    (hC : bound J T (X ∪ singleBand x (c • f)) C) :
    bound J T (X ∪ singleBand x ((u * b + v * c) • f)) (fun z => u * B z + v * C z) := by
  let a := u * b + v * c
  have ha : 0 < a := Set.mem_Ioi.mp (convex_Ioi _ (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr hc) hu hv hs)
  intro t ht α _ m y F δ hδ source below
  have tag (j : α) : ∃ new : Bool, if new then (y j,F j) ∈ singleBand x (a • f)
      else (y j,F j) ∈ X := by
    rcases source j with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  choose new present using tag
  let r (d : ℝ) (j : α) := if new j then d / a else 1
  have pos {d : ℝ} (hd : 0 < d) (j) : 0 < r d j :=
    by unfold r; split; exact div_pos hd ha; exact one_pos
  have side {d : ℝ} {p : Ω → ℝ} (hd : 0 < d) (pay : bound J T (X ∪ singleBand x (d • f)) p) :
      (count J T (fun j ↦ (m j).scale (r d j) (pos hd j)) y t) ≤ showRows G (fun _ : Unit => p) := by
    refine pay ht _ y (fun j => r d j • F j)
      (mul_pos (lt_min one_pos (div_pos hd ha)) hδ) ?_ ?_
    · intro j
      have h := present j
      unfold r
      split at h
      · rename_i hn
        obtain ⟨k,eq⟩ := h
        obtain ⟨he,hf'⟩ := Prod.mk.inj eq
        simp only [hn, ite_true, ← he, ← hf', smul_smul, div_mul_cancel₀ _ ha.ne']
        exact Or.inr (singleBand_mem _ _ _)
      · rename_i hn
        simp [hn]
        exact Or.inl h
    · intro j P
      have hr : min 1 (d / a) ≤ r d j := by
        unfold r
        split
        · exact min_le_right ..
        exact min_le_left ..
      rw [Mask.scale_profile_apply, PL.smul_apply]
      exact (mul_le_mul_of_nonneg_left (below j P) (pos hd j).le).trans
        ((mul_sub ..).le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hr hδ.le) _))
  have balance (j : α) : u * r b j + v * r c j = 1 := by
    unfold r
    split
    · rw [← mul_div_assoc, ← mul_div_assoc v, ← add_div, div_self ha.ne']
    simpa using hs
  exact scale ht T m y hu hv hs (pos hb) (pos hc) balance (side hb hB) (side hc hC)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
