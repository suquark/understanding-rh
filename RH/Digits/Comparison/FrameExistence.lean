module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Comparison.Frame
public import RH.Digits.Comparison.ApertureMass
import RH.Geometry.Width.Width
import RH.Geometry.Integration.Width

/-!
# Sharing geometry with small mass outside the aperture

As in (a:chosenprofile), two anchors cut out the aperture and their
reflections about the axis site, together with that site itself, give
the three shares. Two angular excesses bound the leakage by 8/L.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open ArcCost Filter
open scoped RealInnerProductSpace Classical Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame

variable (L : ℝ) (x : Plane)

private def a : Plane := L • !₂[2, -1]
private def b : Plane := L • !₂[-3, 1]

private def tip : Fin 3 → Plane :=
  ![axis, (2 : ℝ) • axis - a L, (2 : ℝ) • axis - b L]

private def frame : ReadFrame where
  anchors := {a L, b L}
  shares i := {tip L i}

private lemma dot_a : ⟪a L, x⟫ = L * (2 * x 0 - x 1) := by
  rw [a, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg]

private lemma dot_b : ⟪b L, x⟫ = L * (x 1 - 3 * x 0) := by
  rw [b, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg, add_comm]

private lemma profile :
    (frame L).F x = min (max (x 0) 0)
      (min (max (2 * x 0 - ⟪a L, x⟫) 0) (max (2 * x 0 - ⟪b L, x⟫) 0)) := by
  apply eq_of_forall_le_iff
  intro t
  simp [F, Profile.le_mask_apply, Profile.span, Cell.profile_apply, frame, tip,
    Fin.forall_fin_succ, inner_sub_left, real_inner_smul_left]

private lemma profile_le : (frame L).F x ≤ max (x 0) 0 := by
  rw [profile]
  exact min_le_left ..

private lemma profile_pos :
    0 < (frame L).F x ↔ 0 < x 0 ∧ ⟪a L, x⟫ < 2 * x 0 ∧ ⟪b L, x⟫ < 2 * x 0 := by
  simp [profile]

variable {L x}

/-- If both anchor pairings are below twice the horizontal coordinate,
we're in the wider sector. -/
private lemma in_plus (hL : 20 ≤ L) (hx : 0 < x 0)
    (ha : ⟪a L, x⟫ < 2 * x 0) (hb : ⟪b L, x⟫ < 2 * x 0) :
    x ∈ aperturePlus := by
  rw [dot_a] at ha
  rw [dot_b] at hb
  have h : 0 < L := by linarith
  have hLx := mul_le_mul_of_nonneg_right hL hx.le
  refine ⟨hx, (mul_le_mul_iff_right₀ h).mp ?_, (mul_le_mul_iff_right₀ h).mp ?_⟩ <;>
    linarith

/-- In the narrower sector, the anchors don't pay and the profile reaches full value. -/
private lemma in_aperture (hL : 20 ≤ L) (h : x ∈ aperture) :
    (frame L).cell.support x ≤ 0 ∧ (frame L).F x = x 0 := by
  have hL' : 0 ≤ L := by linarith
  have ha : ⟪a L, x⟫ ≤ 0 := by
    rw [dot_a]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.1)
  have hb : ⟪b L, x⟫ ≤ 0 := by
    rw [dot_b]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.2)
  constructor
  · simp [cell, frame, ha, hb]
  · rw [profile, max_eq_left h.1.le]
    refine min_eq_left (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith [h.1]

private lemma frame_profile (hL : 20 ≤ L) : ApertureProfile (frame L).F where
  le := profile_le L
  eqOn h := (in_aperture hL h).2
  outside {x} h := by
    apply le_antisymm _ ((frame L).F.apply_nonneg x)
    by_contra! hp
    obtain ⟨hx, ha, hb⟩ := (profile_pos ..).mp hp
    exact h (in_plus hL hx ha hb)

private lemma border (hL : 20 ≤ L) (x : Plane) :
    (frame L).F x ≤ aperture.indicator (fun z : Plane => z 0) x +
      (angularExcess (a L) ((2 : ℝ) • axis) x +
        angularExcess (b L) ((2 : ℝ) • axis) x) := by
  have ha := angularExcess_nonneg (a L) ((2 : ℝ) • axis) x
  have hb := angularExcess_nonneg (b L) ((2 : ℝ) • axis) x
  by_cases hx : x ∈ aperture
  · rw [Set.indicator_of_mem hx, (in_aperture hL hx).2]
    exact le_add_of_nonneg_right (add_nonneg ha hb)
  rw [Set.indicator_of_notMem hx, zero_add]
  by_cases hp : 0 < (frame L).F x
  · obtain ⟨hs, _, _⟩ := (profile_pos ..).mp hp
    have h : 0 < ⟪a L,x⟫ ∨ 0 < ⟪b L,x⟫ := by
      by_contra! e
      simp only [dot_a, dot_b] at e
      have hL' : 0 < L := by linarith
      have ea := nonpos_of_mul_nonpos_right e.1 hL'
      have eb := nonpos_of_mul_nonpos_right e.2 hL'
      exact hx ⟨hs, sub_nonpos.mp ea, sub_nonpos.mp eb⟩
    rw [profile]
    rcases h with h|h
    · apply le_trans _ (le_add_of_nonneg_right hb)
      rw [angularExcess_eq, real_inner_smul_left, axis_inner, abs_of_pos h,
        abs_of_pos (mul_pos (by norm_num) hs)]
      exact (min_le_right ..).trans (min_le_left ..)
    · apply le_trans _ (le_add_of_nonneg_left ha)
      rw [angularExcess_eq, real_inner_smul_left, axis_inner, abs_of_pos h,
        abs_of_pos (mul_pos (by norm_num) hs)]
      exact (min_le_right ..).trans (min_le_right ..)
  · exact (le_of_not_gt hp).trans (add_nonneg ha hb)

private lemma frame_error (hL : 20 ≤ L) :
    (frame L).F.mass ≤ apertureMass + 8 / L := by
  have hL' : 0 < L := by linarith
  let w := (2 : ℝ) • axis
  have bound (v : Plane) (hv : L ≤ ‖v‖) :
      amount (angularExcess v w) ≤ 4 / L := by
    apply (integral_angularExcess_le v w hL' hv).trans
    simp [w, norm_smul, norm_axis]
    norm_num
  have ha : L ≤ ‖a L‖ := by
    have he : ‖a L‖ ^ 2 = (2*L)^2 + (-L)^2 := by
      rw [plane_norm_sq]
      simp [a, mul_comm]
    nlinarith [norm_nonneg (a L)]
  have hb : L ≤ ‖b L‖ := by
    have he : ‖b L‖ ^ 2 = (-3*L)^2 + L^2 := by
      rw [plane_norm_sq]
      simp [b]
      ring
    nlinarith [norm_nonneg (b L)]
  have ia : Has (angularExcess (a L) w) (amount (angularExcess (a L) w)) :=
    angularExcess_circle ..
  have ib : Has (angularExcess (b L) w) (amount (angularExcess (b L) w)) :=
    angularExcess_circle ..
  have p : Has (frame L).F (frame L).F.mass := measure_pl (frame L).F.toPL
  refine (p.compare (aperture_paid.add (ia.add ib)) (border hL)).trans ?_
  exact add_le_add le_rfl ((add_le_add (bound _ ha) (bound _ hb)).trans (by ring_nf; exact le_rfl))

private lemma frame_good (hL : 20 ≤ L) : (frame L).Good where
  aperture_profile := frame_profile hL
  width := by
    rw [add_comm, ← le_sub_iff_add_le, Cell.width_sup_seg_sub, div_eq_inv_mul]
    refine mul_apertureMass_le _ (f:=fun P => max (⟪finalSite, P⟫ - (frame L).cell.support P) 0) ?_ ?_ ?_
    · apply ArcCost.Admits.has
      let C := (frame L).cell
      let g := ((Pair.mk finalSite 0).pl - C.support)⁺
      convert (Pieces.pl g).admits using 1
      funext P; simp [g,C,posPart_def]
    · exact fun _ => le_max_right ..
    · intro x hx
      apply le_max_of_le_left
      rw [finalSite, real_inner_smul_left, axis_inner, one_div]
      exact (le_sub_self_iff _).mpr (in_aperture hL hx).1
  integral := by
    let g := Profile.span (frame L).anchors
    let f := (frame L).F ⊔ g
    have hf : Has f f.mass := measure_pl f.toPL
    have hg : Has g g.mass := measure_pl g.toPL
    change apertureMass ≤ f.mass - g.mass
    rw [← one_mul apertureMass]
    refine mul_apertureMass_le _ (hf.sub hg) (fun _ => sub_nonneg.mpr (le_max_right ..)) ?_
    intro x hx
    rw [one_mul]
    obtain ⟨h, he⟩ := in_aperture hL hx
    have : g x ≤ 0 := h
    exact (he.ge.trans (le_max_left _ (g x))).trans ((le_sub_self_iff _).mpr this)
  placement x hs := by
    refine or_iff_not_imp_left.mpr ?_
    intro h
    push Not at h
    have ha := h (a L) (by simp [frame])
    have hb := h (b L) (by simp [frame])
    refine ⟨in_plus hL (by linarith) (by linarith) (by linarith), ?_⟩
    intro i
    refine ⟨tip L i, Finset.mem_singleton_self _, ?_⟩
    fin_cases i <;> simp [tip, inner_sub_left, real_inner_smul_left] <;> linarith

/-- A prescribed frame, shared by all digits at this scale. -/
public def atDepth (N : ℕ) : ReadFrame := frame (20 + 8 * N)

public theorem calibrated {N : ℕ} (hn : 0 < (N : ℝ)) :
    (atDepth N).Good ∧ (atDepth N).F.mass ≤ apertureMass + 1 / (N : ℝ) := by
  have hL : 20 ≤ 20 + 8 * (N : ℝ) := by linarith
  exact ⟨frame_good hL, (frame_error hL).trans (add_le_add le_rfl
    ((div_le_div_iff₀ (by linarith : 0 < 20 + 8 * (N : ℝ)) hn).mpr (by linarith)))⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
