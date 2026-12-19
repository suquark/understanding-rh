import RH.Bounds.Levels.RoofApplied
import RH.Bounds.Levels.LevelLaunch

/-! One row book and the same list of windows generate the sensor
table, the residue demands, and the first permitted temperature. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitSum Primes High
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures.Levels

structure FixedRun where
  plan : Plan
  jobs : ℕ → CommonRow.Demand
  k : ℕ

namespace FixedRun
open Peak
variable (t : FixedRun)

def Ready : Prop := Separated t.plan ∧ Fixed t.plan t.jobs t.k

end FixedRun

variable {E I : Type} {n : ℕ} (a : RowBook E I n)
    (q b m p J C A : ℕ) [Fact p.Prime] [Fact q.Prime]
    (DL DI DH : IntervalTable) (ok : Restart.Wait q m p DI)

def fromRows (src : FiniteSlopes.Sheet E × List FiniteSlopes.Branch) : FixedRun :=
  let sheet := src.1
  let pts := a.points ∘ a.order.enum
  let speed := a.speed ∘ a.order.enum
  ⟨sheet.plan q n pts speed a.data,
    sheet.orders p q m pts speed a.data a.output src.2 n, sheet.minimum n a.order.n⟩

def fixedAt : FixedRun :=
  fromRows a q m p (rowsAt a q b m p J C A DL DI DH ok)

variable {Q : DigitPrime ℚ} {P : ScaleParams} (s : Scale Q.q P)
    (he : 1 < p) (hI : s.core.intervals = DI.image (fun t => ((t.1:ℝ),(t.2:ℝ))))
    (hu : ((1/(16000*A):ℚ):ℝ) = (radius P).inner / 2)
    {L : Band} {V : View Plane E} {lows : I → Low Q E}
    {z w : Fin n → E → 𝓞 ℚ}

variable {N : ℕ} (t : ℕ) (shifts : Fin N → Fin (2*t)) (wait : shiftReady q t J shifts)

def runAt : FixedRun :=
  let b := q^t
  let m := b^J
  let p := second q m
  letI : Fact p.val.Prime := ⟨p.property⟩
  let d := ExactBands.rows q m shifts
  fixedAt a q b m p.val J (100*digitExponent+3) A d.1 d.2 DH wait

theorem runAt_jobs : (runAt a q J A DH t shifts wait).jobs =
    launch a q t J A shifts DH wait := rfl

end ExactPrice.Temperatures.Levels
