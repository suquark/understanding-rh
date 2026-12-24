module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Geometry interface for finite wire metrics

For background on shifted crossing and its consequences, see
*Euclidean geometry in the asymptotic spectrum of tensors*.
We work with finite distance matrices. `WireLaws` combines the
two-route inequality with joint convexity of distance.
`Family.insert` assumes we can insert one point at a prescribed
fraction of one segment while preserving the old distances.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- We work with finite distance matrices and state
conditions as predicates on arbitrary matrices of reals. -/
abbrev Distance (I : Type) := I → I → ℝ

variable {I J : Type}

/-- Pull a distance matrix back to an arbitrary list of sites. -/
def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)

/-- The pseudometric condition, as a predicate on distance matrices. -/
structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

/-- A point a fraction of the way from a to b. -/
def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
