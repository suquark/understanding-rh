module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.Defs

/-!
# Normalized pressure over centered labels

For applications of the mask bounds to classical data (sensors, probes).
The input of each mask is a genuine signal on labels; all rows are those
introduced by the masks themselves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L α : Type} [CommRing R] [Field K] [Finite α]

/-- Bose system applying a family of masks to genuine signals.
The base classical data is `V` (always with implicit centering). -/
abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))

end OAI.NumberTheory.ExtendedRiemannHypothesis
