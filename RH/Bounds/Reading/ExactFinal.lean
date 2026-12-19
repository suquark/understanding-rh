module

public import RH.Bounds.PrimePowers.Readout.Cover
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.ProductFormula
public import RH.Prices.Rules.Defs
public import RH.Digits.Comparison.Gain
public import RH.Digits.Arithmetic.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Bounds.PrimePowers.Readout.Box
public import RH.Bounds.PrimePowers.Readout.Amplify
import RH.Bounds.Reading.MaskReach
import RH.Bounds.PrimePowers.Readout.Join
import RH.Prices.Rules.Basic
import RH.Digits.Labels.CenteredPrice
import RH.Tensor.Layout.Geometry

/-!
# Extraction

The lower bounds for a residue mask hold at every residue price.
Transfer this single real inequality at the chosen scale. One auxiliary
comparison works for every output. Interpolation cancels the amplification
factor before the errors from the outputs are summed.
-/

open OAI.NumberTheory.Transcendence.Tensor NumberField Filter Real
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {A L : Type} [Field A]

/-- One ceiling for every signal and both residue characteristics.
The extra 1 also handles an empty system. -/
@[expose] public noncomputable def roof {R : Type} (S : Sensors R L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Option S.I =>
    j.elim 1 (fun i => (S.tent i).row.b))

private lemma roof_pos {R : Type} (S : Sensors R L) : 0 < roof S :=
  zero_lt_one.trans_le (Finset.le_sup' (fun j : Option S.I =>
    j.elim 1 (fun i => (S.tent i).row.b)) (Finset.mem_univ none))

private lemma roof_site {R : Type} (S : Sensors R L) (i : S.I) (s : ℝ) :
    (S.tent i).W s ≤ roof S :=
  ((S.tent i).W_le s).trans (Finset.le_sup' (fun j : Option S.I =>
    j.elim 1 (fun i => (S.tent i).row.b)) (Finset.mem_univ (some i)))

/-- One interpolation budget. The two logarithmic penalties only enter via this sum. -/
@[expose] public noncomputable def Box.recoveryCost {R : Type} [CommRing R]
    (b : Box R) {q : ℕ} (ρ : R →+* ZMod q) (d : ℝ) (s : Plane) : ℝ :=
  indexWidth d s * log b.C.card / b.B + ‖s‖ * (log b.Z'.card - log (Nat.card (Set.range (fun z : b.Z => ρ z))))

/-- Bound the total cost of the two finite sets. -/
private lemma Box.cost_le {R : Type} [CommRing R] (b : Box R) {q : ℕ} (ρ : R →+* ZMod q) (d : ℝ) (s : Plane)
    (hz : Function.Injective (fun z : b.Z => ρ z))
    {α β : ℝ} (hC : log b.C.card ≤ b.B * α)
    (hZ : log b.Z'.card ≤ log b.Z.card + β) :
    b.recoveryCost ρ d s ≤ (2 * |d| + ‖s‖) * α + ‖s‖ * β := by
  have hb : 0 < (b.B : ℝ) := by exact_mod_cast b.pos
  have size : Nat.card (Set.range (fun z : b.Z => ρ z)) = b.Z.card := by
    rw [← Nat.card_congr (Equiv.ofInjective _ hz),Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Box.recoveryCost,size,mul_div_assoc]
  have hr := (div_le_iff₀ hb).mpr (hC.trans_eq (mul_comm _ _))
  have hh : 0 ≤ log b.C.card / (b.B : ℝ) :=
    div_nonneg (log_nonneg (by exact_mod_cast b.nonempty_C.card_pos)) hb.le
  linear_combination (2 * |d| + ‖s‖) * hr + ‖s‖ * hZ + (mul_le_mul_of_nonneg_right (indexWidth_le d s) hh)

/-- The interpolation fee is shared by m² copies. This loss no longer
depends on the site bound or the dilation mesh. -/
@[expose] public noncomputable def laneLoss (q : ℕ) : ℝ :=
  log q / 12

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
