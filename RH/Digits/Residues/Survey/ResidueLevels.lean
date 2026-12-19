module
public import RH.Prices.Places.Sensors.SectorLevel
public import RH.Geometry.Sharing.Bounds.PaperRateRow

/-! The finite boxes include every fixed nonzero sector from some
stage onward. This uses both degree vectors, including taps. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter
namespace ExactPrice.Residue
open Graded SectorSchema
variable {R X I L : Type} [Field R]
    [DecidableEq X] [DecidableEq I] (A : Graded R L X I)
    (x : List X) (i : List I) (hx : ∀ a, a ∈ x) (hi : ∀ b, b ∈ i)

noncomputable def levels (B : ℕ) : List A.LiveTest := by
  classical
  exact (Scan.level x i hx hi B).filterMap fun t =>
    if h : 0 < t.1 ∧ A.sector t.1 t.2 ≠ 0 then some ⟨t,h⟩ else none

theorem visits (a : A.LiveTest) : ∀ᶠ n in atTop, a ∈ levels A x i hx hi n := by
  classical
  filter_upwards [Scan.visit x i hx hi a.val a.property.1] with n h
  refine List.mem_filterMap.mpr ⟨a.val,h,?_⟩
  rw [dite_eq_left a.property]

end ExactPrice.Residue
end
