module
public import RH.Bounds.PrimePowers.Schedule.SectorBends
import all RH.Bounds.PrimePowers.Schedule.SectorBends
import all RH.Bounds.PrimePowers.Sector.SectorNumbered
import all RH.Prices.Places.Profiles.OffsetLineage
import all RH.Prices.Places.Slopes.OffsetModel
import all RH.Bounds.PrimePowers.Gain.Global

/-! The position list is inherited in the low family. At each high
installation it is the product of the new signal list and the fresh
block. The global family changes the lists using the same finite code
as the slope computation. -/
section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Gain High
open NumberField Primes
namespace ExactPrice.Offset.Roster

variable {Q : DigitPrime ℚ} {E ι : Type} [Fintype ι] {L : Band}
    {lows : ι → Low Q E}

def fromLow (r : LowSensors.Resolution) (points : LowPoints L lows)
    (b J C : ℕ) (step : r.η = 1/((b:ℝ)*(b^(J*C))^3))
    (D : Finset (ℚ × ℚ)) (ed : L.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ)))) :
    Roster (r.sensors lows) :=
  ⟨Slopes.from_low r points b J C step,
    IndexOrder.low r points ((Slopes.lowStep_cast b J C).trans step.symm) D ed⟩

variable {P : ScaleParams} {A n : ℕ} (ha : 0 < A) (h : P.c = 1/(2*A))
    (y : Fin n → E → 𝓞 ℚ)

def fromHigh (block : High.Block) : Roster (High.fresh (High.shape (High.radius P)) y block) :=
  ⟨Slopes.from_high ha h y block,⟨(DigitLabels.Labels.fin block.length).pair (DigitLabels.Labels.fin n),
    fun _ => Enumerate.unit,fun _ => Enumerate.empty⟩⟩

def history {S : Sensors (𝓞 ℚ) E} (a : Roster S) : (w : High.Hist) →
    Roster (High.install (High.shape (High.radius P)) y S w)
  | [] => a
  | b :: w =>
    let older := history a w
    let newer := fromHigh ha h y b
    ⟨Sum.rec older.slopes newer.slopes,
      ⟨Enumerate.sum older.order.sensor newer.order.sensor,Sum.rec older.order.head newer.order.head,
        Sum.rec older.order.side newer.order.side⟩⟩

open High.History
open scoped Classical

set_option maxHeartbeats 800000 in
noncomputable def fromTable {R F : Type} {T : Sensors R F}
    {peak goal : ℝ} {d u : T.I → ℝ} (D : Finset Nat.Primes)
    (hp : 0 < peak) (hg : 0 < goal) (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (table : ∀ j, Gain.Table (d j) (u j)) (usable : ∀ j, Gain.Certified (fun p => p ∈ D) goal (table j))
    {book : Book} (fit : ∀ j, SlopeStep.calibrated book (T.tent j) (d j) (u j) peak (table j).δ)
    (a : Roster T) :
    let f := modelOn hp hg window table D (fun j => (usable j).1) (fun j => (usable j).2) (allowed := (fun p => p ∈ D)) (fun _ hp => hp)
    ∀ θ, Roster {T with tent := f.tent θ} := by
  intro f θ
  let code (j k) := primeCode D ((table j).selected k) (table j).order
  let labels (j) : BranchOrder (f.tent θ j) :=
    BranchOrder.grid (N:=(table j).N) hp (table j).positive (table j).margin (window j) (table j).fine
      ⟨a.order.head j,a.order.side j⟩ (fun k => mix (fun p : D => (code j k p : ℝ) * Primes.dLog p.val) θ)
  exact ⟨SlopeStep.modelSlopes D hp hg window table usable fit a.slopes θ,
    ⟨a.order.sensor,fun j => (labels j).heads,fun j => (labels j).sides⟩⟩

end ExactPrice.Offset.Roster
end
