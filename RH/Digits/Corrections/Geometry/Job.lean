module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.JobPeel
public import RH.Digits.Corrections.Polynomial.API
public import RH.Digits.Corrections.Geometry.Geometry
public import RH.Digits.Corrections.Expansion.Run
import RH.Digits.Corrections.Geometry.Propagate
import RH.Digits.Labels.Polytope
import RH.Tactics.Scl

/-!
# Verification of Peel for one clock job

Given a realization over integer labels, the trace maps to a trace
in the target ring of Peel, and we apply `PeelGeom.peel_ends`.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped NumberField

private theorem horiz (p : Params) (P : Plane) : P 0 ≤ p.Z * ‖P‖ := by
  have hZ : 1 ≤ p.Z := by scl unfold [Params.Z] only [p.lower]
  rw [← axis_inner]
  exact (real_inner_le_norm axis P).trans
    (mul_le_mul_of_nonneg_right (by simpa using hZ) (norm_nonneg P))

variable {K : Type} [Field K]
  {p : Params} {γ : 𝓞 K} {E : Type}
  {C : Type} [Fintype C] [DecidableEq C]
  {inside : C → Set Plane} {time : C → ℝ} {ends : Finset C}
  {h : Plane → ℝ} {wall : C → Cell}
  {e : Expr C (Letter p.B)}

/-- Peel on the realized end-cell sum. -/
theorem Job.peel (j : Job p γ E)
    (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
    (geo : PeelGeom p j.Ux.support inside time ends h)
    (hw : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ (wall i).support P)
    (he : IsCorrection p time e)
    {T : View Plane E} (held : j.Held T) {r : E → 𝓞 K}
    (trace : Trace (fun i => T.center.HoldsOn (wall i)) j.letter j.y e ends r) :
    j.Peel T r := by
  intro n _ red V leV hpad
  let w i : Plane → ℝ := (wall i).support
  have run : Trace (fun i x => V.Knows p.q x (w i)) (fun l => red ∘ j.letter l)
      (red ∘ j.y) e ends (red ∘ r) :=
    trace.map (red.compLeft E) fun _ _ hx => View.HoldsOn.knows (U:=wall _) ((hx.mono leV).map red)
  refine geo.peel_ends hw disj (fun i => View.Knows.cell (wall i)) (View.Knows.cell j.Ux) ?_ ?_ (horiz p)
    (fun i _ => PeelGeom.forces_safe he.forces _ i) run
  · intro l
    exact View.HoldsOn.knows (U:=j.Ux) (((held.2 l).mono leV).map red)
  · intro k
    have hp := View.Knows.of_holds_single (q := p.q) ((hpad k).map red)
    refine hp.weaken fun Q => max_le_max ?_ le_rfl
    simp [plane_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
