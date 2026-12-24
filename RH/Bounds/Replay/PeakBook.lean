-- Modified for the v2 source cleanup. See NOTICE.
module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Algebra.Order.Floor.Ring
public import RH.Certificates.Unified.UnifiedForms
public import RH.Prices.Places.Projection.Live

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling
open Setting FiniteRows PriceDescent
variable {K : Subfield ℂ} [NumberField K]

/-- Only nonzero columns at rational positions have variables in the local table. -/
def roster (K : Subfield ℂ) : Submonoid (Obj K Plane) where
  carrier := { x | gridColumn x ∧ x ≠ 0 }
  one_mem' := ⟨map_one _,one_ne_zero⟩
  mul_mem' := by
    rintro x y ⟨a,hx⟩ ⟨b,hy⟩
    exact ⟨(map_mul _ x y).trans (congrArg₂ (·*·) a b),mul_ne_zero hx hy⟩

abbrev Entry (K : Subfield ℂ) := ↥(roster K)

omit [NumberField K] in
lemma shown (x : Entry K) : gridColumn x.val := x.prop.1

omit [NumberField K] in
lemma nz (x : Entry K) : x.val ≠ 0 := x.prop.2

def CertifiedOn (v : FinPlace K) (a : LocalTest (Obj K Plane)) :=
  ∃ B, RationalSites B ∧ AtPrime B v a

variable {v : FinPlace K} {H P : Page K}

lemma mul_cert (v : FinPlace K) (x y : Entry K) :
    CertifiedOn v (.product x.val y.val (x*y).val) := by
  obtain ⟨a,ha⟩ := x.val.exists_rep
  obtain ⟨b,hb⟩ := y.val.exists_rep
  change ∃ B, RationalSites B ∧ AtPrime B v (.product x.val y.val (x.val*y.val))
  have ta : a.val ≠ 0 := Raw.obj_ne.mp (ha.symm ▸ nz x)
  have tb : b.val ≠ 0 := Raw.obj_ne.mp (hb.symm ▸ nz y)
  rw [←ha,←hb,←Raw.prod_obj]
  exact ⟨∅,by simp [RationalSites],.product _ _ _ _ ta tb⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling
end
