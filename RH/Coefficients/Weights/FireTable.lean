module
public import RH.Coefficients.Wires.FireGrid
public import RH.Coefficients.Bose.Substitute
import all RH.Coefficients.Bose.Substitute
import all RH.Coefficients.Bose.ShiftCost
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
lemma splitTaps_symm {X I J : Type} (d : Deg X I × (J →₀ ℕ)) :
    splitTaps.symm d = (d.1.1, d.1.2.sumElim d.2) := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

open Slices
attribute [local implicit_reducible] shift addTaps

section
variable [Finite X] {F : Type} [Field F] (j : R →+* F)

lemma table_of_embed (a : Y → MvPowerSeries X F) (q : MvPolynomial Y (MvPowerSeries X F)) :
    ShiftTable a (embed q) (embed (MvPolynomial.translate a q)) := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  refine table_of_cover (HasShift.of_poly a q) fun d k => ?_
  refine (q.support.finite_toSet.preimage (show Set.InjOn (k + ·) _ from
    (add_right_injective k).injOn)).subset ?_
  intro v hv
  change extra .. ≠ 0 at hv
  change k + v ∈ q.support
  apply MvPolynomial.mem_support_iff.mpr
  intro he
  change MvPolynomial.coeff (k + v) q = 0 at he
  rw [extra,coeff_flat,slice_mul_rename,slice_embed,he,zero_mul,map_zero,zero_mul] at hv
  exact hv rfl

lemma weighted_shift_table (z : Y → Signal R L X) (l : L)
    (p : Signal R L (X ⊕ Y)) (w : BoseWeight F L X) :
    ShiftTable (fun y => plainSeries j l (z y))
      (BoseWeight.rename Sum.inl w l * plainSeries j l p)
      (BoseWeight.rename Sum.inl w l * plainSeries j l (Signal.shift z p)) := by
  obtain ⟨q,hq,htr⟩ := slice_polynomial (fun y => Signal.map j (z y)) l (Signal.map j p l)
  have hh := table_of_embed (fun y => (Signal.map j (z y) l : MvPowerSeries X F))
    (MvPolynomial.C (w l) * q)
  rw [map_mul, map_mul, map_mul, MvPolynomial.translate_C, embed_C, hq, htr] at hh
  rw [← Signal.shift_apply (fun y => Signal.map j (z y)) (Signal.map j p) l,← Signal.map_shift] at hh
  exact hh
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
