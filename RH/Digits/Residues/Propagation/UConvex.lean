-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Digits.Residues.Propagation.UScale
import RH.Coefficients.Masks.Affine
import RH.Bounds.Cold.ShareMove
import RH.Coefficients.Sectors.Basic
import RH.Coefficients.Sectors.Presentation
import RH.Coefficients.Weights.FireScalar
import RH.Coefficients.Wires.FireGrid
import RH.Bounds.PrimePowers.Readout.Defs
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
variable {J} {T : View Plane E}

open Bose Certified Certified.Watch

private theorem see_mono {Z : Type} [Finite Z] {V W : View Plane Z}
    (y : Z → ZMod q) (le : V ≤ W) :
    ∀ᶠ u in G, J.toFamily.seen V y u ≤ J.toFamily.seen W y u := by
  have eq := (View.ires_mono (⊤ : Subring (ZMod q)) y le).res
  filter_upwards [eventually_map.mp (Direct.raw J.width_reading eq)] with u g
  rw [ShareTransfer.nats,ShareTransfer.nats]
  exact mul_le_mul_of_nonneg_right g (Real.log_nonneg (by norm_num))


/-- Discard an extra copy after the masks have been attached.
Every fixed degree uses the same coefficients and the same translation cost. -/
theorem forgetIndex {V : View Plane E} (h : T ≤ V) {X : Batch q E} {b : Ω → ℝ}
    (pay : bound J V X b) : bound J T X b := by
  intro t ht α _ m x F δ hd src below
  have hb := pay ht m x F hd src below
  cases nonempty_fintype α
  let ρ := RingHom.id (ZMod q)
  let R := T.maskBose m x
  let S := V.maskBose m x
  change (S.fire J.toFamily ρ t + value G (-(bill m t))) ≤ _ at hb
  change (R.fire J.toFamily ρ t + value G (-(bill m t))) ≤ _
  rw [← grid_fire,from_grid] at hb ⊢
  let A := R.grid ρ t
  let B := S.grid ρ t
  rintro ⟨⟨n,k⟩,hn,live⟩ ε he
  let ia : A.LiveTest := ⟨⟨n,k⟩,hn,live⟩
  let ib : B.LiveTest := ⟨⟨n,k⟩,hn,live⟩
  have order : A.sectorView n k ≤ B.sectorView n k := by
    apply View.prod_mono _ le_rfl
    exact fun _ _ _ h' i => View.center_mono h (h' i)
  filter_upwards [see_mono (J:=J) (A.sector n k) order, hb ib ε he] with z g e
  exact (div_le_div_of_nonneg_right (add_le_add_left g (A.score k))
    (Nat.cast_nonneg n)).trans e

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
  have side {V : View Plane E} {d : ℝ} {p : Ω → ℝ} (hd : 0 < d) (pay : bound J V (X ∪ singleBand x (d • f)) p) :
      (count J V (fun j ↦ (m j).scale (r d j) (pos hd j)) y t) ≤ showRows G (fun _ : Unit => p) := by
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
  exact scale_views ht T m y hu hv hs (pos hb) (pos hc) balance (side hb hB) (side hc hC)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
