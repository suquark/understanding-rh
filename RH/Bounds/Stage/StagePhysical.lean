module
public import RH.Bounds.Stage.StageReach
public import RH.Digits.Residues.Survey.ResidueRoster
public import RH.Digits.Residues.Survey.ResiduePresent
public import RH.Digits.Residues.Costs.ResidueShift

/-! No reduction modulo a prime at this stage. The live tests are
precisely the integer arrays having a nonzero entry and positive length. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

open SectorSchema SectorSchema.Raw NumberField Certified.RationalRead Graded

variable {L X I : Type} (b : SectorSchema.Raw L X I)
    (δ : Slot X I → Amount)

def row (u : Slot X I) : Line :=
  let c := RawMove.relocate (b.cell u.1 u.2) (b.grid u.1 u.2)
  .plus (.mul (1/u.1) (.var (Issue.global c))) (.const (δ u))

def concrete (B : ℕ) : List Line :=
  (b.level B).filterMap fun u =>
    if 0 < u.1 ∧ b.live u.1 u.2 = true then some (row b δ u) else none

attribute [local implicit_reducible] Bose.map
variable {K : Subfield ℂ} (j : 𝓞 ℚ →+* K) {T : Bose (𝓞 ℚ) L X}
  {t : ℝ} {a : SectorSchema.Raw L X T.I} (fit : SectorSchema.Raw.Fits T t a)
include fit

theorem cast_rows (n : ℕ) (d : Deg X T.I) :
    ((T.map j).graded t 1).sector n d = fun x => (a.entries n d x : K) := by
  have hc : ∀ l i, ((T.map j).graded t 1).coeff l i = j ((T.graded t 1).coeff l i) := by
    intro l i
    simpa only [map_one] using T.graded_map_coeff t j 1 l i
  funext x
  rw [Graded.sector_map (T.graded t 1) ((T.map j).graded t 1) j hc x,fit.entries,map_intCast]

theorem nonzero (n : ℕ) (d : Deg X T.I) :
    a.live n d = true ↔ ((T.map j).graded t 1).sector n d ≠ 0 := by
  rw [a.live_iff,cast_rows j fit]
  simp [Function.ne_iff]

theorem list_eq (e : Slot X T.I → Amount) (B : ℕ) :
    letI := a.rows.eq
    letI := a.taps.eq
    concrete a e B =
      (levels ((T.map j).graded t 1) a.rows.all a.taps.all
        a.rows.cover a.taps.cover B).map (fun r => row a e r.val) := by
  classical
  unfold levels concrete
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro u _
  by_cases h : 0 < u.1 ∧ ((T.map j).graded t 1).sector u.1 u.2 ≠ 0
  · rw [ite_eq_left ((and_congr_right' (nonzero j fit u.1 u.2)).mpr h),dite_eq_left h]
    rfl
  · rw [ite_eq_right (mt (and_congr_right' (nonzero j fit u.1 u.2)).mp h),dite_eq_right h]
    rfl

omit fit in
theorem constant [Nonempty L] (T : Bose (𝓞 ℚ) L X) (t : ℝ) :
    Nonempty ((T.map j).graded t 1).LiveTest := by
  let l : L := Classical.ofNonempty
  let y : Word 1 (0 : Deg X T.I) := ⟨fun _ => 0,by simp⟩
  refine ⟨⟨⟨1,0⟩,one_pos,?_⟩⟩
  intro e
  have h := congrFun e (fun _ => l,y)
  simp [y,sector,Bose.graded,Bose.powers] at h

end ExactPrice.Temperatures
end
