module
public import RH.Digits.Corrections.Evaluate.ClockGrid
public import RH.Digits.Corrections.Expansion.JobObs
public import RH.Digits.Corrections.Geometry.Peel
public import RH.Digits.Corrections.Geometry.Job

/-! Register the fan computed from the four given endpoint slopes.
Its two certificates are required on opposite ends of the clock job. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
open Geometry Filter Arithmetic
variable {p : Params} (j : Pitch p)

def frame : Frame p := ⟨j.Ix,j.Iy,j.Iw,j.triple⟩


end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Geometry Arithmetic NumberField Filter OAI.NumberTheory.Transcendence.Tensor
variable {p : Params} {K : Type} [Field K] [NumberField K] {γ : 𝓞 K} {E : Type}

/-- A successful evaluation supplies integer data for every sufficiently
large finite list of the held rows. All choices precede the place. -/
def Job.TagOn (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ᶠ L in rowLists T (𝓞 K), ∃ (a : Angles) (ha : a.Exact j.toPitch.frame)
    (walls : (Angles.sheet ha).Bin → Cell) (e : Expr (Angles.sheet ha).Bin (Letter p.B)),
    (∀ i P, P ∉ (Angles.sheet ha).fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P) ∧
    IsCorrection p (Angles.sheet ha).time e ∧
    (∀ i, Listed L j.Ux (j.letter i)) ∧ Listed L j.Uy j.y ∧
    Trace (fun i x => Listed L (walls i) x) j.letter j.y e (Angles.sheet ha).ends r

omit [NumberField K] in
lemma Job.tag_on (j : Job p γ E) {a : Angles} (ha : a.Exact j.toPitch.frame)
    {walls : (Angles.sheet ha).Bin → Cell}
    (hw : ∀ i P, P ∉ (Angles.sheet ha).fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P)
    {e : Expr (Angles.sheet ha).Bin (Letter p.B)}
    {T : View Plane E} {r : E → 𝓞 K}
    (he : IsCorrection p (Angles.sheet ha).time e) (held : j.Held T)
    (trace : Trace (fun i ↦ T.center.HoldsOn (walls i)) j.letter j.y e (Angles.sheet ha).ends r) :
    j.TagOn T r := by
  filter_upwards [listCell j.Uy j.y held.1,
    eventually_all.mpr (fun i => listCell j.Ux (j.letter i) (held.2 i)),
    listTrace (V := T) trace walls (fun _ _ h => h)] with S y x tr
  refine ⟨a,ha,walls,e,hw,he,x,y,?_⟩
  exact tr.map (RingHom.id _) (fun _ _ h => h.2)

structure Job.SuccessOn (j : Job p γ E)
    (T : View Plane E) (η : ℝ) (r : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (r e) (Job.widthGoal p η)
  tag : j.TagOn T r
  peel : j.Peel T r

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
