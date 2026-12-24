import Supplement.Sector.Readings
import Supplement.Sector.TicketIdentity

/- The selected member has exactly the rate of the ordinary graded sector
   at the solution printed by the search. All statements refer to the same
   number of copies, degree vectors, geometric sites and common solution. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Thermal.Witness Primes Unified.Observation
open UniformDigits Disk.Binary TicketAmounts

namespace TicketInput.Program
attribute [local instance] nf pb

private lemma printed (q : GroundInput) (sol : List Amount) (a : RawCode) :
    (Certificate.answer q sol (global a)).val =
      (response (Certificate.decodeAt identify q sol)).H (RationalRead.seen identify a) :=
  congrFun (Certificate.answer_ok identify q sol) (global a)

private lemma shift_gap {r t b c y : ℝ} (h : t + (b + c) + y < r) :
    y < r - c - (t + b) := by linarith

variable {J t : ℕ} (hJ : 100000 ≤ J) (hT : OneParameters.threshold J ≤ t)
    (e : Fin (C J t) → ℤ) (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t)

set_option maxHeartbeats 2600000 in
theorem selected_rate (request : ℕ := 0) :
    let v := input hJ hT
    let n := count hJ hT
    let s := scaleFor J t request
    let T := Intervals.gridTable J t e 1
    let out := searchAt hJ hT e he request
    let q := prefixAt out.1
    let sol := out.2.2.1
    let Y := response (Certificate.decodeAt identify q sol)
    fits identify q (Certificate.decodeAt identify q sol) ∧
    ∃ (outer core : Band) (reg : RegularL v.b v.m v.q outer core)
      (ht : Restart.Prints T outer),
      let B := array v n T s reg Lists.inclusion
      let F := array v n T s reg Lists.modTwo
      let c := reference v n T s reg
      let R := Y.H (centerRaw rationals (Whole.table v n)).obj + budget v n T s reg
      ∃ r ∈ numbered hJ hT e request out.1, selectedAt hJ hT e he request = some r ∧
        ∃ (u : B.LiveTest) (a : F.LiveTest),
          u.val = a.val ∧ u.val.1 = r.N ∧ u.val.2.2 ∘ powersEquiv v n T s reg ht = r.powers ∧
          u.val.2.1 ∘ rowsEquiv v n T s reg ht = r.degrees ∧
          RationalRead.seen identify r.array =
            seen (B.sectorView u.val.1 u.val.2) (B.sector u.val.1 u.val.2) ∧
          r.score.val = B.score u.val.2 ∧
          16*(n:ℝ)*Real.log 2 < B.evaluation u Y.H - c - R ∧
          10*(n:ℝ) < B.evaluation u Y.H - c - R := by
  intro v n s T out q sol Y
  obtain ⟨outer,core,reg,ht⟩ := regular J t hJ hT e he
  refine ⟨Certificate.confirmed identify (search_ok hJ hT e he request).2.2.2.1,
    outer,core,reg,ht,?_⟩
  intro B F c R
  obtain ⟨r,hr,picked,_,hn,_,_,_,yes,odd,larger,large⟩ := selected_ok hJ hT e he request
  obtain ⟨u,a,eq,number,powers,rows,name,score⟩ :=
    genuine v n T s reg ht r hn yes odd
  refine ⟨r,hr,picked,u,a,eq,number,powers,rows,name,score,?_⟩
  have label : RationalRead.seen identify (target hJ hT) =
      (centerRaw rationals (Whole.table v n)).obj := by
    let _ := Whole.End.encode v n
    exact central_ok identify (observations_iff v n)
  have money : (allowance hJ hT e request).val = budget v n T s reg + c :=
    base_ok v n T reg ht s (width v)
      (TicketAmounts.direct_scale hJ hT e he (RampWindow.Wide.spacing_spec J t).1 _ _)
  rw [printed,printed,label,name,score,money,← number] at larger large
  exact ⟨shift_gap larger,shift_gap large⟩

end TicketInput.Program
