module
public import RH.Digits.Residues.Survey.ResidueList
public import RH.Digits.Residues.Survey.ResidueLevels

/-! The proof that the integer table survives reduction is used to
index a reading in the correctness statement only. The list of samples
uses only the Boolean tests on the integers. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
open ExactPrice ExactPrice.Residue
namespace SectorSchema.Raw
open RationalOnly Issue RationalRead PriceDescent DigitLabels Offset.Columns NumberField
open PriceDescent.Window Graded

attribute [local implicit_reducible] Bose.map
namespace Fits
variable {L X : Type} [Finite L] [Finite X]
    {p : ℕ} [Fact p.Prime] (ρ : 𝓞 ℚ →+* ZMod p)
    {T : Bose (𝓞 ℚ) L X} {t : ℝ} {b : Raw L X T.I} (h : Fits T t b)
include h

omit [Finite L] [Finite X] in
theorem reduced (n : ℕ) (d : Deg X T.I) :
    ((T.map ρ).graded t 1).sector n d = fun x => (b.entries n d x : ZMod p) := by
  have hc : ∀ l i, ((T.map ρ).graded t 1).coeff l i = ρ ((T.graded t 1).coeff l i) := by
    intro l i
    simpa only [map_one] using T.graded_map_coeff t ρ 1 l i
  funext x
  rw [Graded.sector_map (T.graded t 1) ((T.map ρ).graded t 1) ρ hc x,h.entries,map_intCast]

theorem present (r : ((T.map ρ).graded t 1).LiveTest) :
    (b.reduce p r.val).isSome := by
  have nz := r.prop.2
  rw [h.reduced ρ] at nz
  obtain ⟨l,hl,_⟩ := Rows.printed _ _ _ _ _ (h.shows _ _)
    ((T.graded t 1).sectorView_separates _ _) nz
  rw [reduce,hl]
  rfl

omit [Finite X] in
theorem absent (u : Slot X T.I) (h₀ : ((T.map ρ).graded t 1).sector u.1 u.2 = 0) :
    b.reduce p u = none := by
  rw [h.reduced ρ] at h₀
  exact Rows.empty _ _ _ _ h₀

variable (δ : Slot X T.I → Amount)
def record (h : Fits T t b) (r : ((T.map ρ).graded t 1).LiveTest) : Sample p :=
  ⟨(b.reduce p r.val).get (h.present ρ r),r.val.1,r.prop.1,δ r.val⟩

theorem record_code (r : ((T.map ρ).graded t 1).LiveTest) :
    let a := b.table r.val.1 r.val.2
    (h.record ρ δ r).lift.code =
      Rows.code a.labels a.read (b.entries r.val.1 r.val.2) (b.grid r.val.1 r.val.2) := by
  intro a
  exact ((Lift.get_ok _ _).mp (Option.some_get (h.present ρ r)).symm).symm

theorem same_list (B : ℕ) :
    letI := b.rows.eq
    letI := b.taps.eq
    b.samples p δ B =
      (levels ((T.map ρ).graded t 1) b.rows.all b.taps.all
        b.rows.cover b.taps.cover B).map (h.record ρ δ) := by
  classical
  unfold levels samples
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro u _
  by_cases pos : 0 < u.1
  · by_cases nz : ((T.map ρ).graded t 1).sector u.1 u.2 ≠ 0
    · have eq := Option.some_get (h.present ρ ⟨u,pos,nz⟩)
      change _ = b.reduce p u at eq
      rw [item,dite_eq_left pos,dite_eq_left (And.intro pos nz),← eq]
      rfl
    · rw [dite_eq_right (not_and_of_not_right _ nz)]
      simp only [item,dite_eq_left pos,h.absent ρ u (not_ne_iff.mp nz),Option.map_none]
  · simp only [item,dite_eq_right pos,dite_eq_right (not_and_of_not_left _ pos),Option.map_none]

end Fits
end SectorSchema.Raw
end
