module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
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
variable {F : Type} [Field F] (j : R →+* F)

lemma table_of_embed (a : Y → MvPolynomial X F) (q : MvPolynomial Y (MvPolynomial X F)) :
    ShiftTable a (embed q) (embed (MvPolynomial.translate a q)) := by
  intro d k
  let s := q.support.filter (k ≤ ·)
  let u := s.image (· - k)
  have cover : Function.support (fun j => extra a (embed q) d k j) ⊆ ↑u := by
    intro j hj
    change extra .. ≠ 0 at hj
    have hm : k + j ∈ q.support := by
      apply MvPolynomial.mem_support_iff.mpr
      intro h
      change MvPolynomial.coeff (k + j) q = 0 at h
      rw [extra,coeff_flat,slice_mul_rename,slice_embed,h,zero_mul,MvPolynomial.coeff_zero_apply,zero_mul] at hj
      exact hj rfl
    exact Finset.mem_image.mpr ⟨k+j,Finset.mem_filter.mpr ⟨hm,le_self_add⟩,add_tsub_cancel_left ..⟩
  refine ⟨u.finite_toSet.subset cover, ?_⟩
  have inv (n) (h : n ∈ s) : k + (n - k) = n :=
    add_tsub_cancel_of_le (Finset.mem_filter.mp h).2
  have inj : Set.InjOn (· - k) ↑s := by
    intro i hi j hj eq
    exact (inv i hi).symm.trans ((congrArg (k + ·) eq).trans (inv j hj))
  rw [finsum_eq_sum_of_support_subset _ cover, Finset.sum_image inj]
  have h := congrArg (fun p => MvPolynomial.coeff (d.sumElim k) (embed (MvPolynomial.translate a p)))
    (MvPolynomial.as_sum q)
  have cs {A B ι : Type} [CommSemiring A] (d : B →₀ ℕ)
      (s : Finset ι) (f : ι → MvPolynomial B A) :
      MvPolynomial.coeff d (∑ i ∈ s, f i) = ∑ i ∈ s, MvPolynomial.coeff d (f i) :=
    MvPolynomial.coeff_sum s f d
  simp only [map_sum,cs,coeff_flat,slice_embed,MvPolynomial.coeff_translate_monomial] at h
  rw [coeff_flat, slice_embed,h, ← Finset.sum_subset (show s ⊆ q.support from Finset.filter_subset _ _) ?_]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [extra,coeff_flat,slice_mul_rename,slice_embed,inv n hn,mul_assoc,← nsmul_eq_mul,
      show ∀ p : MvPolynomial X F, MvPolynomial.coeff d ((n.choose k) • p) =
        (n.choose k) • MvPolynomial.coeff d p from fun p => MvPolynomial.coeff_smul _ _ _,
      nsmul_eq_mul,mul_comm]
  · intro i hi hni
    have hle : ¬ k ≤ i := fun h => hni (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [Finsupp.choose_eq_zero_iff.mpr hle]

lemma shift_table (z : Y → Signal R L X) (l : L) (p : Signal R L (X ⊕ Y)) :
    ShiftTable (fun y => Signal.atLabel j l (z y))
      (Signal.atLabel j l p) (Signal.atLabel j l (Signal.shift z p)) := by
  obtain ⟨q,hq,htr⟩ := slice_polynomial (fun y => Signal.map j (z y)) l (Signal.map j p l)
  have hh := table_of_embed (fun y => Signal.map j (z y) l) q
  rw [hq,htr,← Signal.shift_apply (fun y => Signal.map j (z y)) (Signal.map j p) l,
    ← Signal.map_shift] at hh
  exact hh
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
