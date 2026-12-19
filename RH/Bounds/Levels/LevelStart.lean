module
public import RH.Bounds.Levels.LevelCodes
public import RH.Digits.Rows.RowReady
import all RH.Bounds.Stage.StageLow
import all RH.Prices.Places.Sensors.SectorRoster
import all RH.Bounds.PrimePowers.Sector.SectorNumbered
import all RH.Prices.Places.Profiles.OffsetSlope
import all RH.Prices.Places.Profiles.OffsetLineage
import all RH.Bounds.PrimePowers.Low.Reach
import all RH.Bounds.PrimePowers.Low.Net
import all RH.Bounds.PrimePowers.Low.Near

/-! A low signal contributes one row for each distinct rational center
of its intervals. The order is the order of the signals, then the index
in the sorted list of centers. -/
public section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation High High.History
open NumberField Primes
namespace ExactPrice.Temperatures
open Offset
open FiniteSlopes DigitLabels DigitSum LowSensors

namespace Levels

variable {E I : Type} {n : ℕ} (a : RowBook E I n) (eta : ℚ) (D : IntervalTable)

@[expose] def counts (i : I) : ℕ :=
  (Mesh.centers eta (LowRule.read D (a.rule i))).card

@[expose] def indices (k m : ℕ) (h : k = m) : Labels (Fin m) :=
  (Labels.fin k).change
    { toFun i := ⟨i.val, by rw [← h]; exact i.isLt⟩
      invFun i := ⟨i.val, by rw [h]; exact i.isLt⟩
      left_inv _ := rfl
      right_inv _ := rfl }

@[expose] def onGrid (c : I → ℕ) (h : counts a eta D = c) : FiniteSlopes.Sheet E where
  J := Σ i, Fin (c i)
  order := Enumerate.sigma ((Labels.fin a.order.n).change a.order.enum)
    fun i => indices _ _ (congrFun h i)
  arm j :=
    let slope := Slopes.first eta (a.speed j.1)
    ⟨Unit,Empty,Enumerate.unit,Enumerate.empty,
      fun _ => slope.1+slope.2,slope.1-slope.2,fun _ => 0,
      low eta (a.speed j.1) (LowRule.read D (a.rule j.1)) j.2.val⟩
  coefficient j := a.signal j.1

@[expose] def start : FiniteSlopes.Sheet E :=
  onGrid a eta D (counts a eta D) rfl

theorem start_eq (c : I → ℕ) (h : counts a eta D = c) :
    start a eta D = onGrid a eta D c h := by
  cases h
  rfl

end Levels
end ExactPrice.Temperatures
end

section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels DigitSum LowSensors
open NumberField Primes
namespace ExactPrice.Temperatures.Levels
open Offset

theorem start_ok {E I : Type} [Fintype I] {n : ℕ} {a : RowBook E I n}
    {Q : DigitPrime ℚ} {L : Band} {V : View Plane E}
    {lows : I → Low Q E} {y w : Fin n → E → 𝓞 ℚ}
    (p : a.Presents L V lows y w)
    (r : Resolution) (b J C : ℕ) (step : r.η = 1/((b:ℝ)*(b^(J*C))^3))
    (D : IntervalTable) (ed : L.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ)))) :
    start a (Slopes.lowStep b J C) D =
      FiniteSlopes.project (Roster.fromLow r p.lows b J C step D ed)
        (from_low r p.lows (Slopes.lowStep b J C) D) := by
  have count : counts a (Slopes.lowStep b J C) D = fun i => (r.nodes (lows i).S).card := by
    funext i
    exact r.node_count (p.digits D ed i) ((Slopes.lowStep_cast b J C).trans step.symm)
  rw [start_eq a _ D _ count]
  unfold onGrid FiniteSlopes.project
  congr 1
  funext j e
  exact p.low j.1 e

end ExactPrice.Temperatures.Levels
end
