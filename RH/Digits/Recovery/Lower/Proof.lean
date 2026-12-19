module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Digits.Labels.Representation
import RH.Tactics.Pulse

public import RH.Digits.Comparison.FrameExistence
public import RH.Digits.Labels.MaskConvexity
public import RH.Digits.Recovery.Circuits.Circuit
public import RH.Digits.Recovery.Lower.Rate
public import RH.Digits.Comparison.Aperture
public import RH.Digits.Labels.Mask
public import RH.Digits.Labels.Read
public import RH.Digits.Recovery.Tangent.API
import RH.Digits.Recovery.Lower.Accounting
import RH.Digits.Recovery.Depth.Supports
import RH.Digits.Recovery.Tangent.PsiPL
import RH.Digits.Recovery.Circuits.Derived
import RH.Digits.Recovery.Geometry.Support

/-!
# Price secant for pulse saturation

A two-cost argument. Use a conditioning probe on Y to enable
propagation and depth transfer. We probe o at a varying scale t
and use two nearby points:

* At c this is free over the conditioning probe.
* At c(1+σ) we can transmit a boosted depth to b on the target region.

The mirror budget constrains how cheaply this latter depth can be
available. By extrapolation we will get a lower bound at the
desired scale τ, hence also on the finite read cost.

See `Accounting` for controlling the two costs (of conditioning
and completion) and this extrapolation itself. Here we implement
the argument with the probe rules.
-/

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Probes

namespace Secant

variable {q : ℕ} (p : Params q)

/-! ## Probes -/

private def taperPL (a : ℝ) (f : PL) : PL :=
  p.psiPL f ⊓ (p.B ^ 4 • ((f - PL.const (1 + a)) ⊓ (PL.const (q - a) - f))) ⊔ 0

/-- The conditioning probe `seed`, used on Y. -/
private def xProfile : PL := p.c • taperPL p 0 (coord 0)

private lemma x_origin : xProfile p 0 ≤ 0 := by
  change p.c * taper p 0 0 ≤ 0
  apply mul_nonpos_of_nonneg_of_nonpos p.c_pos.le
  exact le_of_not_gt fun h => by linarith [(taper_pos p h).1]

/-- Wave profile Φ used to probe the output (at varying scales).
Cut with the aperture profile F directly since we don't need
a saturation statement throughout the upper cone. -/
private def wave (F : Profile) : PL :=
  F.toPL ⊓ ((p.k : ℝ) • taperPL p (2 * p.eta) (divPL (coord 0) p.k))

private lemma wave_apply (F : Profile) (P : Plane) :
    wave p F P = min (F P) (p.k * taper p (2 * p.eta) (P 0 / p.k)) := rfl

/-! ## Comparing profiles to depths -/

private lemma x_ge_base (P : Plane) : p.seedBase P ≤ xProfile p P := by
  rw [Params.seedBase]
  split
  · rename_i h
    change _ ≤ p.c * taper p 0 (P 0)
    rw [taper_eq p le_rfl (by simpa using h.1) (by simpa using h.2)]
  · exact mul_nonneg p.c_pos.le (taper_nonneg p)

private lemma wave_le_seed (F : Profile) (P : Plane) :
    (p.c • wave p F) P ≤ max (p.seedDep p.k P) 0 := by
  rw [PL.smul_apply, wave_apply]
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) p.c_pos.le).trans
  obtain h | h := le_or_gt (taper p (2 * p.eta) (P 0 / p.k)) 0
  · rw [le_antisymm h (taper_nonneg p), mul_zero, mul_zero]
    exact le_max_right _ _
  obtain ⟨h₁, h₂, h₃⟩ := taper_pos p h
  have := p.eta_pos
  apply le_max_of_le_left
  rw [Params.seedDep, ite_eq_left ⟨by linarith, by linarith⟩, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (mul_nonneg p.c_pos.le (kpos p).le)

private def plus := p.c * (1 + p.sigma)

private lemma plus_nonneg : 0 ≤ plus p :=
  mul_nonneg p.c_pos.le (add_nonneg zero_le_one p.sigma_pos.le)

/-- The paid wave is already zero outside the region of the transfer.
The horizontal taper handles the two ends and the aperture handles slopes. -/
private lemma wave_boost {F : Profile} (hap : ApertureProfile F) (P : Plane) :
    (plus p • wave p F : PL) P ≤ p.boostDep P := by
  rw [PL.smul_apply]
  by_cases ht : P ∈ p.boostRegion
  · have hs := ht.1
    have hψ := p.psi_nonneg (by linarith [hs.1,p.eta_pos] : 1 ≤ P 0 / p.k)
      (by linarith [hs.2,p.eta_pos])
    rw [Params.boostDep,Set.indicator_of_mem ht,plus,mul_assoc (p.c * _)]
    exact mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left
        (max_le (min_le_left _ _) hψ) (kpos p).le)) (plus_nonneg p)
  · rw [Params.boostDep,Set.indicator_of_notMem ht]
    suffices wave p F P ≤ 0 from mul_nonpos_of_nonneg_of_nonpos (plus_nonneg p) this
    by_contra! hw
    rw [wave_apply] at hw
    obtain ⟨hF,h⟩ := lt_min_iff.mp hw
    have hA : P ∈ aperturePlus := by
      by_contra hn
      exact hF.ne (hap.outside hn).symm
    obtain ⟨hs,h₁,h₂⟩ := hA
    obtain ⟨hl,hu,_⟩ := taper_pos p (pos_of_mul_pos_right h (kpos p).le)
    have ht' : 3.1 ≤ p.T :=
      (le_trans (by norm_num) p.B_ge).trans (le_self_pow₀
        (show 1 ≤ p.B from le_trans (by norm_num) p.B_ge) (by decide))
    exact ht ⟨⟨hl.le,hu.le⟩,(le_div_iff₀ hs).mpr (by linarith),
      le_trans ((div_le_iff₀ hs).mpr h₂) ht'⟩

private def yWallPL : PL :=
  (coord 0 + coord 1) ⊔ ((-p.T) • coord 0 - coord 1) ⊔ 0

/-- One finite max-min expression serves every lane. -/
private def paidDepth (F : Profile) : PL :=
  ((-p.W) • coord 0 ⊔ 0) ⊔
    ((p.c * p.k) • taperPL p 0 (divPL (coord 0) p.k)) ⊔ (plus p • wave p F)

private lemma depth_le_paid {F : Profile} (hap : ApertureProfile F) (P : Plane) :
    depth p P ≤ paidDepth p F P := by
  change _ ≤ max (max (wall p P) (baseline p P)) ((plus p • wave p F : PL) P)
  by_cases ht : P ∈ target p
  · have hw : (p.k : ℝ) * p.psi (P 0 / p.k) ≤ P 0 :=
      (mul_comm _ _).le.trans ((le_div_iff₀ (kpos p)).mp
        (p.psi_upper (div_nonneg ht.2.1.le (kpos p).le)))
    apply le_max_of_le_right
    rw [PL.smul_apply, wave_apply, taper_band p ht (by linarith [p.eta_pos]) le_rfl,
      hap.eqOn ht.2, min_eq_right hw, plus, ← mul_assoc]
    exact depth_boosted p ht
  apply le_max_of_le_left
  rcases le_total (P 0) 0 with h | h
  · exact le_max_of_le_left (depth_wall p h).le
  · exact le_max_of_le_right (depth_baseline p h ht)

private lemma yWall_le (P : Plane) : yWall p P ≤ p.Kin.support P := by
  suffices p.W * yWall p P ≤ p.Kin.support P from
    (le_mul_of_one_le_left (le_max_right _ _) (W_ge p)).trans this
  simp only [yWall, mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
  exact max_le (max_le (p.Kin_diagonal P) ((p.Kcom_lower P).trans
    (Cell.support_mono p.Kcom_le_Kin P))) (p.Kin.support_nonneg P)

/-! ## Conditioned depths -/

variable {p} {n : ℕ} {E : Type} {V : View Plane E}
  {s : Setup p V n (ZMod q)} {o : Sig n E (ZMod q)}

section
variable (prop : ProbePropagation)
variable {D : Depth q E} (hs : D.Supports V)
variable (hx : ∀ j, D.Has (D.ι (s.Y j)) (xProfile p))
include prop hs hx

private lemma seeded : s.Seeded D :=
  prop.seed s hs (fun j => (hx j).mono (x_ge_base p))

/-- One model, three facts about genuine signals. No formal algebra is transported. -/
private lemma certify [Fact q.Prime] (transfer : DepthTransfer) (ho : Pulse s o)
    (F : Profile) :
    (∀ j, D.Has (D.ι (o j)) (p.c • wave p F : PL)) ∧
    (∀ j, D.Has (D.ι (s.b j)) (fun P => max (wall p P) (baseline p P))) ∧
    (∀ j, D.Has (D.ι ((o - s.b) j)) p.boostDep) := by
  have seed : s.Seeded D := seeded prop hs hx
  refine ⟨fun j => (seed ho.derived le_rfl (by omega) j).nonneg.mono (wave_le_seed p F),
    fun j => ?_,transfer ho hs seed⟩
  have dw : D.Has (D.ι (s.b j)) (wall p) :=
    (hs (s.held_b j)).mono (fun P => max_le (p.Kcom_horizontal P) (p.Kcom.support_nonneg P))
  exact dw.sup (prop.base s hs (fun t u => (le_abs_self _).trans
    ((taper_lipschitz p 0).dist_le_mul t u)) hx j)

end

/-- The model at the increased scale needs just the last two genuine facts and its
own requested output. It need not run propagation or transfer. -/
private lemma complete_lane {D : Depth q E}
    {F : Profile} (hap : ApertureProfile F) (j)
    (hb : D.Has (D.ι (s.b j)) (fun P => max (wall p P) (baseline p P)))
    (hd : D.Has (D.ι ((o - s.b) j)) p.boostDep)
    (hw : D.Has (D.ι (o j)) (plus p • wave p F : PL)) :
    D.Has (D.ι (s.b j)) (paidDepth p F) := by
  have dt := hw.sub_same (hd.mono (wave_boost p hap))
  rw [Pi.sub_apply, ← map_sub, sub_sub_cancel] at dt
  exact hb.sup dt

end Secant

/-! ## Prices -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
