-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Upper.DemandScale
public import RH.Prices.Places.Projection.Live
public import RH.Tensor.Layout.Geometry

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit

variable {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X}
    {p : ℕ} [Fact p.Prime] (ρ : 𝓞 ℚ →+* ZMod p)

def rep (x : ZMod p) : 𝓞 ℚ := x.val

@[simp] lemma rep_zero : rep (0 : ZMod p) = 0 := by simp [rep]
@[simp] lemma rep_one : rep (1 : ZMod p) = 1 := by rw [rep,ZMod.val_one,Nat.cast_one]
@[simp] lemma read_rep (x : ZMod p) : ρ (rep x) = x := by simp [rep]

omit [Finite X] in
@[simp] lemma read_vec (T : X → ZMod p) : ρ ∘ rep ∘ T = T := by ext; simp

omit [Finite X] in
lemma valid {T : X → 𝓞 ℚ} (nz : ρ ∘ T ≠ 0) : T ≠ 0 := by
  intro e
  apply nz
  ext
  simp [e]

omit [Finite X] [Finite Y] in
lemma read_mul (T : X → ZMod p) (U : Y → ZMod p) :
    ρ ∘ tmul (rep ∘ T) (rep ∘ U) = tmul T U := by ext; simp [tmul]

omit [Finite X] in
lemma pure_lift {T : X → ZMod p} (ht : L.Pure T) : ∃ A : X → 𝓞 ℚ, L.Pure A ∧ ρ ∘ A = T := by
  obtain ⟨s,c,h,at_h,eq⟩ := ht
  refine ⟨fun x => rep c * ∏ i ∈ s, rep (h i x),
    ⟨s,rep c,fun i x => rep (h i x),fun i x y he =>
      congrArg rep (at_h i x y he),fun _ => rfl⟩, ?_⟩
  funext x
  simp only [Function.comp_apply,map_mul,map_prod,read_rep,eq]

end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
