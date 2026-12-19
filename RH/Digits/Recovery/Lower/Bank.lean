module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Circuits.Sig
public import RH.Digits.Recovery.Lower.Sector
public import Mathlib.NumberTheory.NumberField.Basic
public import RH.Digits.Labels.Holds
public import RH.Geometry.Width.Cell
public import RH.Digits.Arithmetic.Defs

/-!
# High seed: geometric payload

An interface for items 1–4 of Definition a:seed. See also the high digit circuit
(a:clock). The eventual upgrade uses the following variant.

* No signs: absorb negatives into anchor `y` and product `w`. Scramble acts before
  summing packets.
* Open sectors and endpoints. Instead of a holding cell for `w` with support bounds,
  we request virtual localization to endpoints (`localize`) and the projected product
  rule there (`agree`). This is convenient when re-splitting `x`.
* Record sector *overlap* in the right half-plane, not an integral bound.
* Sizes/counts are polynomial (in `m`, width polylog) where needed. No size restrictions
  on holding cells; no `w` width bounds.
* Two stages, via the parameter `Z` for wall height: the bank from the last multiplication
  and the bank after re-splitting the shared factors `x` with larger `Z`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

/-- Auxiliary data of a seed. -/
structure SeedBank (K : Type) [Field K] [NumberField K] (n : ℕ) (E : Type) where
  /-- Scale for slope intervals. -/
  M : ℝ
  /-- List indices for shared first factors. -/
  X : Type
  /-- Term indices (one per output packet). -/
  W : Type
  [fintypeX : Fintype X]
  [fintypeW : Fintype W]
  /-- Which shared first factor is used in each output packet. -/
  key : W → X
  Ix : X → ClockSector
  Iy : W → ClockSector
  Iw : W → ClockSector
  /-- Holding cells. -/
  xSites : X → Finset Plane
  Uy : W → Cell
  /-- Shared first factors. -/
  x : X → Sig n E (𝓞 K)
  /-- Anchor packets. -/
  y : W → Sig n E (𝓞 K)
  /-- Output packets. -/
  w : W → Sig n E (𝓞 K)
  /-- Permutations acting on packets. -/
  perm : W → E → Equiv.Perm (Fin n)
  /-- Rational coordinates carried by a recorded bank. The older construction
  of unrestricted banks has no rationality hypothesis. Its empty data
  and equal endpoints cannot pass the rational checks for any row. -/
  xGrid : X → Finset (Fin 2 → ℚ) := fun _ => ∅
  leftQ : X → ℚ := fun _ => 0
  rightQ : X → ℚ := fun _ => 0
  yLoQ : W → ℚ := fun _ => 0
  yHiQ : W → ℚ := fun _ => 0
  wLoQ : W → ℚ := fun _ => 0
  wHiQ : W → ℚ := fun _ => 0

namespace SeedBank

attribute [instance] fintypeX fintypeW

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (S : SeedBank K n E)

/-- The old positions for a second split are the output sites of the first split. -/
def Ux (i : S.X) := Cell.hull (S.xSites i)

/-- Wall height after re-splitting. -/
abbrev splitZ (m : ℕ) (M : ℝ) := ((m : ℝ) * M) ^ 60

/-- Pull signals to different labels. -/
def pull {E' : Type} (f : E' → E) : SeedBank K n E' :=
  { S with
    x i j := S.x i j ∘ f
    y i j := S.y i j ∘ f
    w i j := S.w i j ∘ f
    perm i := S.perm i ∘ f }

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
