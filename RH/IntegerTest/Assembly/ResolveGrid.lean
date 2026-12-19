import RH.IntegerTest.Assembly.DirectClock
import RH.IntegerTest.Assembly.DirectGrid
import RH.IntegerTest.Assembly.ResolvePlan
import RH.IntegerTest.Assembly.ResolveBounds
import RH.Bounds.PrimePowers.Sector.SectorActual
import RH.Bounds.Assembly.DemandBudget
import RH.Geometry.Grid.Geodesic

/-! One physical table determines the search and its comparison.
The first conclusion is independent of the upper estimate. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness
open DigitSum Resonance ExactPrice.Temperatures
open ResidueGrowth
namespace ResidueGrowth.Ordinary

local instance nfPair : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance primePair : PrimeBase rationals := PrimeBase.of_equiv identify

open TensorRate

open Activation.High
attribute [local instance] rationalChart

theorem at_row {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (idx : Grid.Cases j A) :
    let x := table j A
    let run := Grid.fixed hj ha idx x.book
    run.Stable ∧ (¬ Within idx →
      High.RowEstimate (ShortFit.allowedKit rationals) identify.toRingHom →
      Peak.Excludes run.plan) := by
  obtain ⟨Q,hq,hh,_,hv,digits⟩ := rat_height_named
  have hb : base j A = Q.q ^ start j A := by rw [hq]; rfl
  have cut : Round.roundCut Q.q j A ≤ base j A := by rw [hq]; exact (Grid.scale_ready j A).2
  obtain ⟨H,L,I,test,code,hDH,hDI,hDL⟩ :=
    Grid.valid Q.prime_q.one_lt hj ha hb rfl cut idx.property
  let s := row_scale hj ha hq test code
  have huge : 1000000 ≤ Q.q := by rw [hq]; decide
  let Z := ShortFit.allowedKit rationals
  let P := pairedAt Z identify (ints identify.toRingHom) Q.res
  let : NeZero (copies j A) := ⟨(copies_pos j A).ne'⟩
  have : NeBot (plus Z) := ExactPrice.RationalOnly.populated identify stock.1 stock.2
  have fees : DigitNeeds s shift (copies j A) P.sheet := copies_ok hq s (A:=A) rfl P.sheet
  have row_table : (table j A).Collected Z identify.toRingHom Q P s (100*digitExponent+3) pad :=
    produced Z identify.toRingHom Q hq hh hv digits s P (A:=A) rfl
      (formula j A) (formula_ok hj A) fees
  obtain ⟨fE,nE,fI,V,lows,y,shown,adm,width,rich⟩ := row_table
  obtain ⟨hl,high,power,room⟩ := limits hq s (A:=A) rfl
  let aux := rational_auxiliary Q hv s.m room
  have live := RowBook.ordinary_stable Z identify.toRingHom identify Q
    (parameters hj ha) (100*digitExponent+3) ha rfl (inner ha rfl) s P hl
    pad (totalWidth Q.q pad 43) (charge_cap Q hv pad) high power aux (log_eight huge)
    _ _ _ hDH hDI hDL (table j A).book shown adm width rich
  have eq := canonical hj ha idx (table j A).book hq (b:=s.b) rfl s.m_eq aux.prime
    (Levels.second_ok Q hv s.m room).symm
    (Restart.live s Q.prime_q.pos aux.prime.property.one_lt hDI)
  dsimp only
  rw [← eq]
  refine ⟨live.1,fun bad => live.2 ?_⟩
  exact station_excess idx hq test code hDH hDI bad

end ResidueGrowth.Ordinary
end
