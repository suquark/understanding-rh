module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Lower.Bank
public import RH.Digits.Recovery.Circuits.Spec
import Mathlib.NumberTheory.NumberField.Basic
import RH.Digits.Labels.Holds
import RH.Geometry.Width.Cell
import RH.Digits.Recovery.Geometry.Wall
import RH.Tactics.Pulse
import RH.Digits.Recovery.Circuits.CircuitMap
import RH.Digits.Arithmetic.Width

/-!
# Packet structure of a high seed

Extraction from the last fork. See "Geometry of the last multiplication".
-/

noncomputable section

/-! ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

/-- Scale for the seed slope bounds. -/
def seedM := p.B ^ 210

theorem seedM_lower : 1000 * (q : ℝ) ≤ p.seedM := by
  pulse_bound p unfold [seedM]

theorem seedM_le : p.seedM ≤ p.B ^ 2000 := by
  pulse_bound p unfold [seedM]

theorem seedM_pow_le : p.seedM ^ 10 ≤ p.W := by
  pulse_bound p unfold [seedM]

theorem ratio {u v a : ℝ} (hg : p.g ≤ v - u)
    (h : |(v - a) / (v - u) - 1 / q| ≤ 2 * p.chi) :
    (a - u) / (v - u) ∈ Set.Icc (1 - 2 / (q : ℝ)) (1 - 1 / (2 * q)) := by
  have hsum : (a - u) / (v - u) = 1 - (v - a) / (v - u) := by
    field_simp [(p.g_pos.trans_le hg).ne']
    ring
  rw [hsum]
  rw [abs_le] at h
  rw [Set.mem_Icc]
  pulse_bound p [h]

variable {p}

namespace Bin

/-- Clock slope interval of a regular bin. -/
def reg.clockSector {i : p.Bin} (hi : i.reg) : ClockSector where
  lo := i.lo
  hi := i.hi
  sep := hi.lo_lt_hi

theorem reg.clockSector_iff {i : p.Bin} (hi : i.reg) {P : Plane} :
    hi.clockSector.interior P ↔ P ∈ i.sector :=
  hi.sector_iff.symm

theorem reg.seedBound {i : p.Bin} (hi : i.reg) :
    hi.clockSector.MBound p.seedM := by
  have hU : p.U ≤ p.seedM := by pulse_bound p unfold [seedM]
  exact ⟨(neg_le_neg hU).trans hi.neg_U_le_lo, hi.hi_le_U.trans hU⟩

/-- A retained triple gives a clock triple. -/
theorem Retain.toClock {x y w : p.Bin} (h : x.Retain y w p.k) (hk : p.k = q) :
    ClockTriple q p.seedM h.regX.clockSector h.regY.clockSector h.regW.clockSector := by
  have hx : x.hi ∈ x.I := ⟨h.regX.lo_lt_hi.le, le_rfl⟩
  have hy : y.lo ∈ y.I := ⟨le_rfl, h.regY.lo_lt_hi.le⟩
  have hg : p.g ≤ y.lo - x.hi := gap h.1 h.2.1 hx hy
  have hlen : p.mesh ≤ (y.lo - x.hi) / (q : ℝ) ^ 2 := by
    pulse_bound p [hg, p.mesh_le]
  refine ⟨h.regX.seedBound, h.regY.seedBound, h.regW.seedBound, ?_,
    h.regX.length.le.trans hlen, h.regY.length.le.trans hlen, fun a ha ↦ ?_⟩
  · apply le_trans _ hg
    pulse_bound p unfold [seedM]
  · have hr := h.stable hx hy ha
    rw [hk] at hr
    exact ratio p hg hr

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-! ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

namespace Extract

/-- A first factor is used only on a left-accepted sector. -/
abbrev Keys (p : Params q) := Bool × {i : p.Bin // i.AcceptX}

/-- Slope sector for a key. -/
noncomputable def sector (a : Keys p) : ClockSector :=
  a.2.2.1.clockSector

theorem overlap (P : Plane) :
    Nat.card {a : Keys p // (sector a).interior P} ≤ 2 := by
  let f (a : {a : Keys p // (sector a).interior P}) := a.val.1
  have inj : Function.Injective f := by
    rintro ⟨⟨b, i, hi⟩, hiP⟩ ⟨⟨c, j, hj⟩, hjP⟩ h
    refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
    exact Params.Bin.eq_of_sector (hi.1.clockSector_iff.mp hiP) (hj.1.clockSector_iff.mp hjP)
  simpa using Nat.card_le_card_of_injective f inj

/-- Output packets: one per retained triple, per branch. -/
abbrev Triples (p : Params q) :=
  {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k}

open scoped Classical in
theorem card_le (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    Fintype.card (Keys p) ≤ m ^ C ∧ Fintype.card (Bool × Triples p) ≤ m ^ C := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    pulse_bound p [hsize, p.card_bin_le]
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [Fintype.card_prod, Fintype.card_prod]
    pulse_bound p [hsize, p.card_bin_le]

variable {walls : Walls p}

/-- Seed wall bound from the pulse wall bound. -/
theorem wall (walls : Walls p) {i : p.Bin} (hi : i.reg)
    (P : Plane) (hp : ¬ hi.clockSector.interior P) :
    p.seedM ^ 10 * ‖P‖ ≤ (walls.poly i).support P :=
  (mul_le_mul_of_nonneg_right p.seedM_pow_le (norm_nonneg _)).trans
    (walls.wall i P (hp <| hi.clockSector_iff.mpr ·))

open scoped Classical in
/-- Write the output as a sum over triples. -/
theorem out_eq {R : Type} [CommRing R] (g : Branch p n E R) :
    g.out p.k = ∑ a : Triples p, g.w a.val.1 a.val.2.1 a.val.2.2 := by
  let s : Finset (p.Bin × p.Bin × p.Bin) := {a | a.1.Retain a.2.1 a.2.2 p.k}
  refine Eq.trans ?_ (Finset.sum_subtype s (by simp [s]) (fun a ↦ g.w a.1 a.2.1 a.2.2))
  simp only [s, Branch.out, retained, Finset.sum_filter, Fintype.sum_prod_type]

variable {R : Type} [CommRing R]

/-- Fold a minus sign into a branch. -/
def flipY (g : Branch p n E R) : Branch p n E R where
  x := g.x
  y i := -g.y i
  w i j l := -g.w i j l

theorem flipY_out (g : Branch p n E R) :
    (flipY g).out p.k = -g.out p.k := by
  simp [flipY, Branch.out, Finset.sum_neg_distrib]

end Extract

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
