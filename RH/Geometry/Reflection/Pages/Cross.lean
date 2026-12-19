module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Pages
public import RH.Tensor.Wires.Basic
public import RH.Tensor.Cost.Labels
public import RH.Geometry.Reflection.Pages.Data

/-! # The reflected point and its two neighbours -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/-- The reveal site on page two. -/
def revealSite : Plane := !₂[-1, 1]

/-- Its reflection into the other page. -/
def reflected : Plane := !₂[-1, -1]

/-- The two vertices in the first page together with the reflected vertex. -/
def mirrorTriangle (T w : ℝ) : Finset Plane := {reflected,!₂[-w*T,-w],!₂[w,w]}

/-- Pay for a word on the reflected triangle and one permutation on the
control sites. The loss is a width per letter. -/
noncomputable def mirrorPrice (q n : ℕ) (S : Finset Plane) (T w loss : ℝ) :=
  n * (Real.log q * (Flat.width (mirrorTriangle T w) - loss)) +
    Flat.width S * Real.log n.factorial

variable {T w : ℝ} {B S : Finset Plane}

lemma MirrorData.controls (h : MirrorData T w B S) (ho : 0 ∈ S) : Controls S := by
  refine ⟨ho, h.lower, ?_⟩
  obtain ⟨a, b, ha, hb, ha', hb'⟩ := h.axis
  refine ⟨_, ha', _, hb', fun he => ?_⟩
  have : a = b := congrArg (fun x : Plane => x 0) he
  linarith [h.one_le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
