module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.ProductFormula

public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
import RH.Bounds.PrimePowers.Sensors.Bose

/-! Sensor damping subtracts the row and tap budgets from their
intercepts. The same formulas are used for the entire finite table. -/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open NumberField OAI.NumberTheory.Transcendence Tensor Arith
open Real

variable {K L : Type} [Field K] (S : Sensors (𝓞 K) L)
  (V : View Plane L) (h R : S.I → ℝ)

private abbrev Rows := Empty ⊕ Σ i, (S.masks i).Y
private abbrev Taps := Empty ⊕ Σ i, (S.masks i).Tap

private def rowBudget : Rows S → ℝ :=
  Sum.elim Empty.elim fun y => h y.1 + R y.1

private def tapBudget (W : ℝ) : Taps S → ℝ :=
  Sum.elim Empty.elim fun y =>
    h y.1 + R y.1 + (Sum.elim (fun _ => exp (-R y.1)) (fun _ => exp (-W)) y.2)

private theorem damp_bose (W : ℝ) (hb : ∀ i, 0 ≤ h i + R i)
    (u : ℝ) (hu : 0 ≤ u) :
    damp (S.bose V) (rowBudget S h R) (tapBudget S h R W) u =
      (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
        (fun _ => u * exp (-W))).bose V := by
  let U := (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
      (fun _ => u * exp (-W))).bose V
  change _ = (S.bose V).place U.row U.loc
  unfold damp
  congr 1
  · funext x
    change Rows S at x
    rcases x with x | ⟨i, y⟩
    · exact x.elim
    refine Pair.ext rfl ?_
    change (S.tent i).row.b - u * (h i + R i) =
      (S.tent i).row.b - max (u * (h i + R i)) 0
    rw [max_eq_left (mul_nonneg hu (hb i))]
  · funext j
    change Taps S at j
    rcases j with j | ⟨i, f | ⟨y, g⟩⟩
    · exact j.elim
    · refine Pair.ext rfl ?_
      change ((S.tent i).head f).b - u * (h i + R i + exp (-R i)) =
        ((S.tent i).head f).b - (max (u * (h i + R i)) 0 + max (u * exp (-R i)) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (exp_pos _).le),
        ← mul_add]
    · refine Pair.ext rfl ?_
      change ((S.tent i).side g).b - u * (h i + R i + exp (-W)) =
        ((S.tent i).side g).b - (max (u * (h i + R i)) 0 + max (u * exp (-W)) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (exp_pos _).le),
        ← mul_add]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
