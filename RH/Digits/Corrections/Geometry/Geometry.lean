module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.Params
public import RH.Tensor.Cost.Price
public import RH.Digits.Labels.Certificates

/-!
# Geometry interface for peeling off the correction

Used to verify "Peel" (free knowledge modulo α^N) for a high digit.
The profile chosen for `h` in the paper is `10 max(ℓ,0)`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Propagation region `h` for free reading.
Here `u` is the support function of the polytope holding the letters. -/
structure PeelGeom (p : Params) (u : Plane → ℝ)
    {C : Type} (inside : C → Set Plane) (time : C → ℝ) (ends : Finset C)
    (h : Plane → ℝ) : Prop where
  nonneg (P) : 0 ≤ h P
  shape : View.Knows.OnCell h
  wall (P) : h P ≤ p.Z * ‖P‖
  letter (P) : h P ≤ u P
  read (i) : i ∈ ends → ∀ P ∈ inside i, P 0 ≤ h P
  /-- A support function vanishes on the starting cell and pays for
  the target on the ending cell. On all other cells a wall pays for it. -/
  separator (src dst) (fast : p.a ≤ time dst - time src) :
    ∃ f : Plane → ℝ, View.Knows.OnCell f ∧
      (∀ P, f P ≤ p.Z * ‖P‖) ∧
      (∀ P ∈ inside src, f P ≤ 0) ∧ (∀ P ∈ inside dst, h P ≤ f P) ∧
      (∀ P, f P ≤ max (u P) (p.V * P 0))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
