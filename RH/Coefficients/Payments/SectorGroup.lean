module
public import RH.Bounds.PrimePowers.Balance.SectorDominance
public import RH.Geometry.Sharing.Models.PaperLaw
public import RH.Coefficients.Masks.Approx
public import RH.Coefficients.Masks.Read

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable (F : Readout G R L)
attribute [local implicit_reducible] addRows addTaps mask masks
variable {X α β : Type} [Finite X] [Finite α] [Finite β]
    (T : Bose R L X) (M : α → Mask) (x : α → Signal R L X)
    (N : β → Mask) (y : β → Signal R L X)

variable {t : ℝ}

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (j : R →+* K) [Finite L]

/-- One new mask per group suffices. Requests in the same group need
not ask for equal profiles, only a common pointwise upper bound. -/
theorem group_cover {ι : Type} [Fintype ι]
    (ht : 0 < t)
    (z : ι → Signal R L X) (g f : ι → PL)
    (gap : ∀ i, f i 0 < g i 0)
    (read : ∀ i, (T.masks N y).Read (Signal.rename Sum.inl (z i)) (g i))
    (paid : ∀ i, ∃ a, z a = x i ∧ (M i).profile ≤ f a) :
    measured (coldReadout Z j t) T M x t ≤
      measured (coldReadout Z j t) T N y t + value (plus Z) (∑ i, quote t (f i - g i)⁺) := by
  choose A low inside high same using fun i => Mask.cover_gap (gap i)
  let F := coldReadout Z j t (L:=L)
  let U := T.masks N y
  let u := fun i => Signal.rename (Sum.inl : X → X ⊕ (Σ i, (N i).Y)) (z i)
  have lo : Lower F t := fun {_} _ T A z => lower Z j t ht T A z
  have hi : Upper Z j t L := upper Z j t ht L
  have cmp := family_dom F U M (fun i => Signal.rename Sum.inl (x i)) A u lo
    (hi.free Z j) (by
      intro i
      obtain ⟨a,e,b⟩ := paid i
      rw [←e]
      exact ⟨_,U.read_masks A u a,(b 0).trans_lt (inside a),b.trans (low a)⟩)
  have upper := Upper.family U A u Z j hi g read high
  simp only [same,finsum_eq_sum_of_fintype] at upper
  have step := (family_add F T M x N y lo).trans (cmp.trans upper)
  apply cancel_value (d:=bill N t)
  refine step.trans_eq ?_
  conv_rhs =>
    rw [add_right_comm]
    lhs
    rw [measured,add_assoc,←value_add,neg_add_cancel,value_zero,add_zero]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
