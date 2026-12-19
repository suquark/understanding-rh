module
import all RH.Bounds.PrimePowers.High.RoofInputs
import RH.Prices.Places.Slopes.PlainSame
public import RH.Bounds.Levels.LevelCodes
public import RH.Digits.Rows.RowReady
import all RH.Bounds.PrimePowers.Schedule.SectorBends
import all RH.Bounds.Stage.StageHigh
import all RH.Bounds.PrimePowers.High.NumericHistory
import all RH.Prices.Places.Sensors.SectorRoster
import all RH.Prices.Places.Profiles.OffsetLineage
import all RH.Prices.Places.Profiles.OffsetSlope
import all RH.Bounds.PrimePowers.High.Install
import all RH.Bounds.PrimePowers.High.Tents

/-! The finite installation and the mathematical installation use the
same ordering, including repeated stage entries. -/
section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation High High.History
open NumberField Primes
namespace ExactPrice.Temperatures
open Offset
open FiniteSlopes DigitSum

namespace Levels

variable {L : Type} {S : Sensors (𝓞 ℚ) L} {P : ScaleParams} {A n : ℕ}
    (ha : 0 < A) (hc : P.c = 1/(2*A)) (y : Fin n → L → 𝓞 ℚ)
    (out : Fin n → L → ℤ) (lane : ∀ i e, out i e = (y i e).val.num) (a : Roster S)
    (base : S.I → Height)

theorem projected_append {T : Sensors (𝓞 ℚ) L} (b : Roster T) (next : T.I → Height) :
    append (FiniteSlopes.project a base) (FiniteSlopes.project b next) =
      FiniteSlopes.project (a.append b) (Sum.elim base next) := by
  unfold FiniteSlopes.project append
  congr 1 <;> funext i <;> cases i <;> rfl

private theorem fresh_eq (b : BlockData) (m : ℕ) (hm : m = b.roots.values.length) :
    fresh A out b = freshAt A out b m hm := by
  subst m
  rfl

include lane

theorem fresh_ok (b : BlockData) :
    fresh A out b = FiniteSlopes.project (Roster.fromHigh ha hc y b.batch)
      (fun i => b.value A (b.roots.length_block b.stage) i.1) := by
  rw [fresh_eq (A:=A) out b b.batch.length (b.roots.length_block b.stage)]
  dsimp only [freshAt,FiniteSlopes.project]
  congr 1
  · funext i
    have e : (b.batch.get i.1).stage = b.stage := by
      simp [BlockData.batch,Roots.block]
    exact congrArg (fun u => branch A u (b.value A (b.roots.length_block b.stage) i.1)) e.symm
  · funext i l
    exact lane i.2 l

theorem install_ok (rows : List BlockData) :
    ∃ H : (High.install (shape (radius P)) y S (rows.map BlockData.batch)).I → Height,
      install A out (FiniteSlopes.project a base) rows =
        FiniteSlopes.project (Roster.history ha hc y a (rows.map BlockData.batch)) H ∧
      ((∀ j, (base j).Matches (S.tent j)) → (∀ b ∈ rows, b.roots.positive) →
        ∀ j, (H j).Matches ((High.install (shape (radius P)) y S (rows.map BlockData.batch)).tent j)) := by
  induction rows with
  | nil => exact ⟨base,rfl,fun old _ => old⟩
  | cons b rows ih =>
    obtain ⟨H,eq,matchH⟩ := ih
    rw [List.map_cons,install,fresh_ok ha hc y out lane,eq,projected_append]
    refine ⟨_,rfl,?_⟩
    intro old good
    rintro (j | j)
    · exact matchH old (fun x hx => good x (List.mem_cons_of_mem _ hx)) j
    · have pos := good b List.mem_cons_self
      change (b.value A (b.roots.length_block b.stage) j.1).Matches (shape (radius P) (b.batch.get j.1))
      have hv : b.batch.get j.1 =
          ⟨b.stage,center b.roots.k (b.roots.values.get (j.1.cast (b.roots.length_block b.stage)))⟩ := by
        rw [List.get_eq_getElem]
        exact List.getElem_map ..
      rw [hv]
      simp only [BlockData.value,BlockData.heights,List.get_eq_getElem,List.getElem_map]
      exact high_ok ha hc pos.1 (pos.2 _ (List.getElem_mem _)) _

theorem build_ok (b : Book) (good : b.good) (old : ∀ j, (base j).Matches (S.tent j)) :
    ∃ H : (High.install (shape (radius P)) y S b.hist).I → Height,
      build A out (FiniteSlopes.project a base) b =
        FiniteSlopes.project (Roster.history ha hc y a b.hist) H ∧
      ∀ j, (H j).Matches ((High.install (shape (radius P)) y S b.hist).tent j) := by
  rw [← blocks_hist b]
  obtain ⟨H,eq,ok⟩ := install_ok ha hc y out lane a base (blocks b)
  exact ⟨H,eq,ok old (blocks_positive b good)⟩

omit lane

open Filter

/-- A third-stage entry uses a fixed slope and a rational power.
The common numerical row needs no test comparing output columns. -/
noncomputable def shared_ok (T : Sensors (𝓞 ℚ) L) (r : Roots) (pos : r.positive)
    {p : ℕ}
    (valid : ∀ j i, T.Has (y j) ((r.auxiliary (radius P)).get i) ∧
      ((r.auxiliary (radius P)).get i).Small (bound (radius P)))
    (seen : ∀ᶠ x : ℝ in atTop, ∃ (m : ℕ) (i : Fin (r.auxiliary (radius P)).length),
      1/100 * (x/(p:ℝ)^m) ≤ ((r.auxiliary (radius P)).get i).W (x/(p:ℝ)^m)) :
    Common T y p (bound (radius P)) (shared A r) := by
  let used := r.auxiliary (radius P)
  have len : (shared A r).length = used.length := by simp [shared, used, Roots.auxiliary]
  let agree (i : Fin used.length) :
      Σ (s : Slopes (used.get i)) (o : BranchOrder (used.get i)), {h : Height //
        h.Matches (used.get i) ∧ (shared A r).get (i.cast len.symm) = armOf s o h} := by
    have hi : i.val < r.values.length := by simpa [used,Roots.auxiliary] using i.isLt
    have he : used.get i = shape (radius P) ⟨.third,center r.k r.values[i.val]⟩ := by
      rw [List.get_eq_getElem]
      exact List.getElem_map ..
    have ha' : (shared A r).get (i.cast len.symm) = branch A .third (high A r.k r.values[i.val]) := by
      rw [List.get_eq_getElem]
      exact List.getElem_map ..
    rw [he,ha']
    exact ⟨Slopes.high (radius P) ⟨.third,center r.k r.values[i.val]⟩
      (32*A) (Slopes.highStep_cast P ha hc),⟨Enumerate.unit,Enumerate.empty⟩,
      high A r.k r.values[i.val],high_ok ha hc pos.1 (pos.2 _ (List.getElem_mem hi)) .third,rfl⟩
  refine ⟨used,valid,seen,(fun i => (agree i).1),(fun i => (agree i).2.1),
    (fun i => (agree i).2.2.val),(fun i => (agree i).2.2.property.1),len,fun i => ?_⟩
  simpa using (agree (i.cast len)).2.2.property.2

end Levels
end ExactPrice.Temperatures
end
