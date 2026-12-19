module
public import RH.Coefficients.FiniteCuts.Tables.Narrow
public import RH.Bounds.PrimePowers.Low.GridSensor
public import RH.Bounds.PrimePowers.Sensors.Holds

/-! Only the requested finite rows and the actual low sensors. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

open Activation Activation.LowSensors Primes NumberField Real
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
variable {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K} {ρ : ℝ}
    {V : View Plane E} {rows : Finset (Plane × (E → 𝓞 K))}


def entries (S : Sensors (𝓞 K) E) (rows : Finset (Plane × (E → 𝓞 K))) (v : FinPlace K)
    (m : ℕ) : Catalogue v.whole E (↥rows ⊕ S.I) where
  p := v.resPrime.val
  label
    | .inl i => v.toWhole ∘ i.val.2
    | .inr i => v.toWhole ∘ S.z i
  tag
    | .inl _ => m
    | .inr _ => 1
  profile
    | .inl i => Pair.pl ⟨i.val.1,0⟩
    | .inr i => (S.tent i).mask.profile.rescale v.resPrime.val

theorem inside_grid_finite {n : ℕ} {ys : Fin n → E → 𝓞 K}
    (hρ : 0 < ρ) (valid : ∀ a ∈ rows, V.center.Holds a.1 a.2)
    (test : ∀ i, Local (entries S rows v s.m) s.core ρ s.m (v.toWhole ∘ ys i)) :
    Plan V S v.toWhole v.resPrime.val s.m
      (Plan.narrow (strip (Q:=Q) s v (ρ/2))) Plan.aim
      (fun j => v.toWhole ∘ ys j) := by
  apply finite_plan (T:=entries S rows v s.m) (B:=s.core)
    v.resPrime.property.pos hρ test (fun _ hw => hw)
  intro M Y _ c U sub given i
  cases i with
  | inl i =>
    exact .read (.tap (.holds (((valid _ i.property).pull_center sub).map v.toWhole)))
  | inr j => exact given j


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
