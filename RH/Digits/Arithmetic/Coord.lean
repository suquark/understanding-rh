module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.Width

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Module
open scoped Classical

/-- Only the rational comparison field is charted. Each algebraic integer
has one signed coordinate. Evaluation at one embedding suffices to bound it. -/
public class IntegralChart (K : Type*) [Field K] [NumberField K] where
  integer : 𝓞 K ≃+* ℤ
  point : K →+* ℂ

variable (K : Type*) [Field K] [NumberField K] [IntegralChart K]

public abbrev chartIntegral : 𝓞 K ≃+* ℤ :=
  IntegralChart.integer (K := K)

/-- Keep the two bits in the existing numerical schedule. -/
@[expose] public def coordBits (_F : Type*) [Field _F] [NumberField _F] [IntegralChart _F] :
    ℕ := 2

@[expose] public def widthCoordCost : ℝ := coordBits K

public lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost coordBits
  positivity

variable {K} {h : ℝ} {x : 𝓞 K}

public lemma chart_cast (y : 𝓞 K) : ((chartIntegral K y : ℤ) : 𝓞 K) = y := by
  apply (chartIntegral K).injective
  rw [map_intCast, Int.cast_id]

public lemma WidthLE.coord (hx : WidthLE x h) :
    |(chartIntegral K x : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  have bound := hx ((Int.castRingHom ℂ).comp (chartIntegral K).toRingHom)
  change ‖(chartIntegral K x : ℂ)‖ ≤ Real.exp h at bound
  rw [Complex.norm_intCast] at bound
  exact bound.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (widthCoordCost_pos K).le))

public lemma WidthLE.of_coord (hx : |(chartIntegral K x : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  intro σ
  have eq : σ x = (chartIntegral K x : ℂ) :=
    (congrArg σ (chart_cast x).symm).trans (map_intCast σ _)
  rw [eq, Complex.norm_intCast]
  exact hx.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (widthCoordCost_pos K).le))

end OAI.NumberTheory.ExtendedRiemannHypothesis
