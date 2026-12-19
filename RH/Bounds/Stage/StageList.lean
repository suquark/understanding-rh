module
public import RH.Bounds.Stage.StagePhysical
public import RH.Bounds.Assembly.DemandPressure
public import RH.Bounds.Demand.DemandConvex
import Mathlib.Tactic.Ring

/-! All lengths and degrees have their own finite integer table. The
same shift function is used in the interval on both sides. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

open SectorSchema SectorSchema.Raw NumberField Certified.RationalRead Graded
attribute [local implicit_reducible] Bose.map
variable {L X : Type} [Finite L] [Finite X] {K : Subfield ℂ} [NumberField K]
    (w : ℚ ≃+* K) (Z : Kit K) (j : 𝓞 ℚ →+* K) {T : Bose (𝓞 ℚ) L X}
    {t : ℝ} {a : SectorSchema.Raw L X T.I} (fit : SectorSchema.Raw.Fits T t a)
    (c : ℝ) (e : Slot X T.I → Amount)
    (he : ∀ u, |(e u).val - (T.score t u.2 / u.1 - c)| ≤ slack.val)

include fit he
theorem row_ok (v : ((T.map j).graded t 1).LiveTest) :
    tracks w Z (fun i u => ((T.map j).graded t 1).evaluation i u.H - c) v (row a e v.val) := by
  let n := v.val.1
  let d := v.val.2
  let A := (T.map j).graded t 1
  let b := a.table n d
  let g := a.grid n d
  let Y := (T.graded t 1).sectorView n d
  let U := A.sector n d
  have hz : ∀ x, U x = (a.entries n d x : K) := by
    intro x
    exact congrFun (cast_rows j fit n d) x
  have geo := Watch.Direct.realize (Certified.Watch.Direct.trial_table Z) _ _
    (Offset.Columns.recover b.labels b.read (a.entries n d) (Survey.site ∘ g) Y (fit.shows n d)) U
  filter_upwards [(issued Z).eventually geo] with x h
  have eq : x.H (ticket Y.layout (Y.expand U)) =
      x.H (ticket ((a.cell n d).base.map (Survey.site ∘ g)) ((a.cell n d).tensor w)) := by
    rw [show (a.cell n d).tensor w = _ from
      Offset.Columns.tensor b.labels b.read (a.entries n d) w hz]
    exact congrArg (· * Real.log 2) h
  change |((↑(1 / (n:ℚ)):ℝ) * x.H (RationalRead.seen w (RawMove.relocate (a.cell n d) g)) +
    (e v.val).val) - ((x.H (ticket Y.layout (Y.expand U)) + T.score t d) / n - c)| ≤ _
  erw [RawMove.relocate_eq w (a.cell n d) g,← eq]
  push_cast
  have id (r : ℝ) : (r + T.score t d) / n - c = (1/(n:ℝ)) * r + (T.score t d / n - c) := by
    ring
  rw [id,add_sub_add_left_eq_sub]
  exact he v.val

theorem box_ok [Nonempty L] :
    Listing w Z (fun i u => ((T.map j).graded t 1).evaluation i u.H - c) (concrete a e) := by
  let := a.rows.eq
  let := a.taps.eq
  refine ⟨constant j T t,?_,?_⟩
  · intro v
    filter_upwards [visits ((T.map j).graded t 1) a.rows.all a.taps.all a.rows.cover
      a.taps.cover v] with B mem
    rw [list_eq j fit e B]
    exact ⟨_,List.mem_map_of_mem mem,row_ok w Z j fit c e he v⟩
  · intro B f mem
    rw [list_eq j fit e B] at mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨v,row_ok w Z j fit c e he v⟩

end ExactPrice.Temperatures
end
