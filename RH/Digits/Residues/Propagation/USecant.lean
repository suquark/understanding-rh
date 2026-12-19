module
public import RH.Digits.Residues.Propagation.DemandRowCompare
public import RH.Digits.Residues.Propagation.UConvex
public import RH.Digits.Comparison.FrameExistence
public import RH.Digits.Recovery.Circuits.Circuit
public import RH.Digits.Recovery.Lower.Rate
public import RH.Digits.Comparison.Aperture
public import RH.Digits.Recovery.Depth.ProbeSpec
import RH.Digits.Recovery.Depth.Probe
import RH.Digits.Recovery.Tangent.Transfer
public import RH.Digits.Recovery.Tangent.API
import all RH.Digits.Recovery.Lower.Proof
import RH.Digits.Recovery.Lower.Accounting
import RH.Digits.Recovery.Depth.Supports
import RH.Tactics.Pulse
import RH.Digits.Recovery.Circuits.Derived
import RH.Digits.Labels.Representation
import RH.Digits.Recovery.Geometry.Support
import RH.Digits.Recovery.Tangent.PsiPL
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Filter PriceDescent.Window Probes Secant
open Function (swap)
variable {Ω : Type*} {G : Filter Ω} {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
  {n : ℕ} {p : Params q} {τ : ℝ} {V : View Plane E}
  {s : Setup p V n (ZMod q)} {o : Sig n E (ZMod q)} {J : Ice G (ZMod q)}

/-- Follow the finite read on each row through both endpoints of
the secant. The comparison of the final panels uses error r times ε. -/
theorem read_secant
    (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) (ht : p.B⁻¹ ≤ τ) (ht' : τ ≤ 1)
    (ho : Pulse s o) (N : ℕ) (hN : 0 < N)
    (mirror : ∀ᶠ u in G, n * (Real.log q * mirrorRate - (p.B ^ 110)⁻¹) ≤
      J.center (V ⊔ View.copy !₂[-1, 1] (swap s.b)) u - J.center V u)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u in G,
      n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤
      J.maskCost V (swap o) (scaleSites (ReadFrame.atDepth N).shares τ) u + ε := by
  let r := ReadFrame.atDepth N
  let F := r.F
  have hap : ApertureProfile F := (ReadFrame.calibrated (by exact_mod_cast hN : 0 < (N:ℝ))).1.aperture_profile
  let u := scaleSites r.shares τ
  let read := J.maskCost V (swap o) u
  let X := singleBand (swap s.Y) (xProfile p)
  let O (t : ℝ) := singleBand (swap o) (t • wave p F)
  have hX : X.Finite := singleBand_finite _ _
  have hO (t : ℝ) : (O t).Finite := singleBand_finite _ _
  -- Compute the conditioning and completion bounds with the same mesh.
  obtain ⟨C,D,start,finish,cost⟩ := account p
  have addX {B : Batch q E} (h : B.Finite) {d : Ω → ℝ} (pay : Rows.bound J V B d) :
      Rows.bound J V (X ∪ B) (fun z => d z + n * C) := by
    have hinc := Rows.extend_band (g:=yWallPL p) h (swap s.Y)
      ((x_origin p).trans (le_max_right _ _)) (fun j => (paperDepth.supports V B (s.hY j)).mono (yWall_le p)) start pay
    rwa [Nat.card_fin, Set.union_comm] at hinc
  have base {Y : Batch q E} (sub : X ⊆ Y) :=
    certify probePropagation (paperDepth.supports V Y) (paperDepth.request_band V _ sub) depthTransfer ho F
  obtain ⟨free,_,_⟩ := base (Set.Subset.refl X)
  have hd : p.c < Secant.plus p := lt_mul_of_one_lt_right p.c_pos (lt_add_of_pos_right _ p.sigma_pos)
  have ht0 : 0 ≤ τ := (inv_nonneg.mpr p.B_pos.le).trans ht
  have hbτ : Secant.plus p < τ := by unfold Secant.plus; pulse_bound p [ht]
  have hu : Rows.bound J V X (fun z => J.center V z + n * C) := by
    simpa only [Set.union_empty] using addX Set.finite_empty (Rows.null J)
  have hc : Rows.bound J V (X ∪ O p.c) (fun z => J.center V z + n * C) := by
    have zeroBill : ArcCost.Allowance
        (fun P => max ((p.c • wave p F : PL) P - (p.c • wave p F : PL) P) 0) 0 := by
      simpa only [sub_self,max_self] using ArcCost.Allowance.zero
    simpa using Rows.extend_band (g:=p.c • wave p F) hX (swap o) le_rfl free zeroBill hu
  have he : Rows.bound J V (X ∪ O τ) (fun z => J.center V z + read z + n * C) := by
    refine addX (hO τ) (Rows.cost_le_table _ u ?_)
    intro P
    rw [show Profile.mask u = F.scale τ from Profile.mask_image_smul r.shares ht0, F.scale_apply ht0]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
  -- Both bills cover every common-scale implementation at the corresponding endpoint.
  let l := (τ - Secant.plus p) / (τ - p.c)
  let r := (Secant.plus p - p.c) / (τ - p.c)
  have dt := sub_pos.mpr (hd.trans hbτ)
  have hl := div_pos (sub_pos.mpr hbτ) dt
  have hr := div_pos (sub_pos.mpr hd) dt
  have ls : l + r = 1 := by
    unfold l r
    rw [← add_div, sub_add_sub_cancel, div_self dt.ne']
  have mid : l * p.c + r * τ = Secant.plus p := by
    unfold l r
    field_simp
    ring
  let y (z : Ω) := J.center V z + n * C + r * read z
  have paid : Rows.bound J V (X ∪ O (Secant.plus p)) y := by
    have h := Rows.costs_mix (swap o) p.c_pos (p.c_pos.trans (hd.trans hbτ)) hl.le hr.le ls hc he
    have hy : (fun z => l * (J.center V z + n * C) + r * (J.center V z + read z + n * C)) = y := by
      funext z
      unfold y
      linear_combination (J.center V z + n * C) * ls
    rwa [mid, hy] at h
  have hG := depth_le_paid p hap
  have upper : ∀ᶠ z in G, J.center (V ⊔ View.copy !₂[-1, 1] (swap s.b)) z ≤
      y z + n * (D + (p.B ^ 110)⁻¹/2) + r * ε := by
    have hb := hX.union (hO (Secant.plus p))
    have hi (P : Plane) : inner ℝ !₂[-1, 1] P = P 1 - P 0 := by
      simp [plane_inner, sub_eq_add_neg, add_comm]
    let A := (p.k:ℝ)*(p.T+2)
    have hA : 0 < A := mul_pos (kpos p) (by linarith [T_ge p])
    have majorant (P : Plane) : inner ℝ !₂[-1, 1] P ≤ A * rhoPL p P := by
      rw [hi]
      exact (shell_cap p P).1
    have done : ArcCost.Allowance ((shell p).indicator
        (fun P => max (inner ℝ !₂[-1, 1] P - paidDepth p F P) 0)) D := by
      apply finish.weaken
      intro P
      by_cases hp : P ∈ shell p
      · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,hi]
        exact max_le_max (sub_le_sub_left (hG P) _) le_rfl
      · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp]
    obtain ⟨_,baseline,err⟩ := base (Y:=X ∪ O (Secant.plus p)) Set.subset_union_left
    have hh := Rows.completion (ρ:=rhoPL p) hb paid (swap s.b) !₂[-1, 1] (paidDepth p F)
      (fun P => (depth_nonneg p P).trans (hG P))
      (fun j => complete_lane (s := s) (o := o) hap j
        (baseline j) (err j)
        (paperDepth.request_band V _ Set.subset_union_right j))
      (rho_smul p) (rho_nonneg p) (rho_cap p) A hA majorant
      (show 0 < (p.B ^ 110)⁻¹/2 by have := p.B_pos; positivity) done (mul_pos hr hε)
    simpa only [Nat.card_fin] using! hh
  filter_upwards [upper,mirror] with z paidCopy cut
  change _ ≤ read z + ε
  apply price_secant p cost hB ht' hr (div_mul_cancel₀ _ dt.ne')
  unfold y at paidCopy
  linarith only [paidCopy,cut]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
