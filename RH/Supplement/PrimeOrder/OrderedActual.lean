module
public import RH.Supplement.PrimeOrder.OrderedQueue
import all RH.Supplement.PrimeOrder.OrderedProof
import all RH.Bounds.Levels.LevelStart
import all RH.Bounds.Levels.LevelAgree
import all RH.Bounds.Stage.StageLow
import all RH.Bounds.Stage.StageHigh
import all RH.Bounds.PrimePowers.High.NumericHistory
import all RH.Prices.Places.Sensors.SectorRoster
import all RH.Prices.Places.Slopes.OffsetModel
import all RH.Bounds.PrimePowers.Gain.Global

/-! The program reads a printed row book, rational intervals, and
integer parameters. The selection, its signs, the perturbed coordinates
and the proof of the plan occur only in the correctness theorem. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis DigitSum
open Activation High Primes
namespace ExactPrice.Offset.PageOrder
variable {E I : Type} {n : ℕ}

def produce (a : RowBook E I n) (B : IntervalTable) (book : History.Book)
    (b m J C A k : ℕ) : PageOrder E :=
  read a.data (Temperatures.Levels.start a (Slopes.lowStep b J C) B) A a.output book b
    (rowCount (lowWidth b m C) (1/(16000*A))) k

end ExactPrice.Offset.PageOrder
end

section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Gain High Primes
open High.History NumberField DigitSum LowSensors ExactPrice.Temperatures
namespace ExactPrice.Offset.Roster

variable {E I : Type} [Fintype I] {n : ℕ} (a : RowBook E I n) (B : IntervalTable)
    {L : Band} {V : View Plane E} {Q : DigitPrime ℚ} {low : I → Low Q E}
    {y w : Fin n → E → 𝓞 ℚ} (ok : a.Presents L V low y w) (r : Resolution)
    {P : ScaleParams} {A C : ℕ} (ha : 0 < A) (h : P.c = 1/(2*A))
    (batch : Block) (past : Hist)
    {p : Scale Q.q P}
    (step : r.η = 1/((p.b:ℝ)*(p.b^(P.J*C))^3))
    (hB : L.intervals = B.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    {peak goal : ℝ} {d u : (High.fresh (shape (radius P)) y batch).I → ℝ} {book : Book}
    (hp : 0 < peak) (hg : 0 < goal)
    (window : ∀ j, ((High.fresh (shape (radius P)) y batch).tent j).Window (d j) (u j) peak)
    (table : ∀ j, Gain.Table (d j) (u j))
    (usable : ∀ j, Gain.Certified (fun p' => p' ∈ SlopeStep.pool book p.b) goal (table j))
    (fit : ∀ j, SlopeStep.calibrated book ((High.fresh (shape (radius P)) y batch).tent j)
      (d j) (u j) peak (table j).δ)

theorem ordered (θ : SlopeStep.pool book p.b → ℝ) (x : (High.fresh (shape (radius P)) y batch).I → ℝ)
    (level : ∀ j, (table j).N = rowCount (lowWidth p.b p.m C) (1/(16000*A)))
    (mem : List.IsSuffix (batch :: past) book.hist)
    (k : ℕ) :
    let init := fromLow r ok.lows p.b P.J C step B hB
    let old := history ha h y init past
    let live := fromTable _ hp hg window table usable fit (fromHigh ha h y batch) θ
    (PageOrder.produce a B book p.b p.m P.J C A k).contains (old.append (live.lower x)) := by
  intro init old live
  let N := rowCount (lowWidth p.b p.m C) (1/(16000*A))
  let gap := Slopes.lowStep p.b P.J C
  obtain ⟨a',rows,place,rfl,rfl⟩ := Serial.locate book mem
  have entered := Serial.contains (Levels.start a gap B) A a.output book N a' rows place
  let base := from_low r ok.lows gap B
  obtain ⟨left,active,_⟩ := Levels.install_ok ha h y a.output ok.high init base rows
  let right := fun j : (High.fresh (shape (radius P)) y a'.batch).I =>
    a'.value A (a'.roots.length_block a'.stage) j.1
  refine ⟨Sum.elim left right,?_⟩
  have start := Levels.start_ok ok r p.b P.J C step B hB
  unfold gap at entered
  rw [start, active, Levels.fresh_ok ha h y a.output ok.high] at entered
  have live_eq := projected _ hp hg window table usable fit (fromHigh ha h y a'.batch) θ x right level
  rw [← live_eq] at entered
  have joined := Levels.projected_append old left (live.lower x) right
  change FiniteSlopes.project (old.append (live.lower x)) (Sum.elim left right) ∈
    Serial.all (Levels.start a (Slopes.lowStep p.b P.J C) B) A a.output book N
  rw [← joined, start]
  exact entered

end ExactPrice.Offset.Roster
end
