module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Basic

/-! Radial probe profiles and requests (ERH, Definition `t:probe-def`). -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E : Type}

/-- Probe lists are represented as sets (finite for the purposes of cost).
The primitives use sets so that adding a probe twice is
the same request predicate up to set equality. -/
abbrev Batch (q : ℕ) (E : Type) := Set ((E → ZMod q) × PL)

/-- Request that every component of vector signal `x` is probed at profile `f`. -/
def singleBand {i : Type} (x : E → i → ZMod q) (f : PL) : Batch q E :=
  Set.range fun a ↦ ((fun e ↦ x e a), f)

theorem singleBand_mem {i : Type} (x : E → i → ZMod q) (f : PL) (a : i) :
    ((fun e ↦ x e a), f) ∈ singleBand x f := Set.mem_range_self a

theorem singleBand_finite {i : Type} [Finite i] (x : E → i → ZMod q) (f : PL) :
    (singleBand x f).Finite := Set.finite_range _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
