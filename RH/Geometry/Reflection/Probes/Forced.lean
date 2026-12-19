module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Probes.Future
public import RH.Geometry.Reflection.Probes.Batch
public import RH.Digits.Labels.Holds

/-! # Probe requests at a fixed input precision -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {q : ℕ} {E I J : Type}

/-- World based on (the centered) `T` and equipped with reach for
all requests in `X`, to within `ε`. -/
structure Based (T : View Plane E) (X : Batch q E)
    (W : Bose (ZMod q) E I) (ε : ℝ) : Prop where
  label : T.center ≤ W.label.center
  reach : ∀ z ∈ X, Reach W (Signal.C z.1) z.2 ε

variable {T : View Plane E} {X : Batch q E} {ε δ : ℝ}
  {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {x : E → ZMod q}

theorem Based.relax (h : Based T X W ε) (hle : ε ≤ δ) : Based T X W δ :=
  ⟨h.label, fun z hz ↦ (h.reach z hz).relax hle⟩

theorem Based.future (h : Based T X W ε) {e : I → J} (he : Future W V e) :
    Based T X V ε := by
  refine ⟨h.label.trans he.embeds.label, fun z hz ↦ ?_⟩
  simpa only [Signal.rename_C] using (h.reach z hz).rename he.embeds

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
