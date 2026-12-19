module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.TapPL
public import RH.Coefficients.Phase.Basic
public import RH.Bounds.PrimePowers.Transfer.Regions

/-!
# Localizing in cut arrangements

Each signal of interest at a stage will be *resolved*: a sum of pieces localized to
cells of the given cut arrangement. Localization is witnessed by a high-sided convex
profile tapped on the piece.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Bose
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

variable {C : Finset Cut} {s t : Set C} {P Q : Plane}

lemma Fits.unique (hs : Fits s P) (ht : Fits t P) : s = t := by
  ext c
  specialize hs c
  specialize ht c
  split_ifs at hs ht <;> grind

lemma fits_zero : Fits (∅ : Set C) 0 := by
  intro c
  simpa using c.val.pos

lemma Fits.close (hs : Fits s P) (ht : Fits s Q) : Close C P Q := by
  intro c hc
  specialize hs ⟨c, hc⟩
  specialize ht ⟨c, hc⟩
  split_ifs at hs ht
  · exact Or.inr ⟨hs.le, ht.le⟩
  · exact Or.inl ⟨hs.le, ht.le⟩

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R L X Y : Type} [CommRing R]
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {m i : ℕ}
  {H : ℝ}
  {x y : Signal R L X}

def inside (s : Set C) : Set Plane := {u | Fits s u}

/-- Localized via a nonnegative, high-sided convex profile. Off center we also have
vanishing of the polynomial constant term, for using the two-tag product rule. -/
structure Localized (T : Bose R L X) (H : ℝ) (s : Set C) (x : Signal R L X) : Prop where
  witness : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ P, f P ≤ H → Fits s P
  vanishes : s ≠ ∅ → ∀ l, MvPolynomial.constantCoeff (x l) = 0

namespace Localized

lemma embeds (hx : Localized T H s x) (he : T.Embeds U e) :
    Localized U H s (Signal.rename e x) where
  witness := by
    obtain ⟨f, hf, h⟩ := hx.witness
    exact ⟨f, he.tapped hf, h⟩
  vanishes hs l := by rw [Signal.rename_apply, MvPolynomial.constantCoeff_rename, hx.vanishes hs]

end Localized

/-- A decomposition into localized pieces. -/
structure Resolution (T : Bose R L X) (H : ℝ) (x : Signal R L X)
    (u : Region C → Signal R L X) : Prop where
  sum : ∑ s, u s = x
  loc (s : Region C) : Localized T H s.val (u s)

namespace Resolution

variable {r : Region C} {u v : Region C → Signal R L X}

lemma embeds (hx : Resolution T H x u) (he : T.Embeds U e) :
    Resolution U H (Signal.rename e x) (fun s => Signal.rename e (u s)) where
  sum := by rw [← map_sum, hx.sum]
  loc s := (hx.loc s).embeds he

end Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
