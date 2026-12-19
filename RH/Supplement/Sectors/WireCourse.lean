module
public import RH.Supplement.Intervals.ChannelRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pay for a list of wires of independent sizes on every certificate for the sector table. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.IssuedLevel
open Certified.RationalRead.LocalBound.FiniteDemand

open Channel

namespace Signal

variable (jobs : List RationalRead.Job) (A : List Ask) (m : ℕ) (g : GroundInput)

def addTests : GroundInput :=
  ⟨(Channel.requests A m).geometry ++ g.geometry, jobs.map (Channel.panel A m) ++ g.arithmetic⟩

def askAll := augment (addTests jobs A m g)

def charge (j : RationalRead.Job) (p : ↥j.primes) (l : Issue.Reading → Amount) (a : Ask) :=
  l (Issue.atPrime j p (word a.sites a.k))

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {y : Readings K}
    (ok : fits w (askAll jobs A m g) y)
    (j : RationalRead.Job) (hj : j ∈ jobs) (p : ↥j.primes)
    (a : Ask) (ha : a ∈ A)

include ok in
theorem obtained :
    Meets (addTests jobs A m g) (Algebraic.columns (response y) ∘ Issue.decode w) := by
  apply meet
  rw [← Test.rename_ok]
  exact ok

include ok in
theorem more :
    Meets g (Algebraic.columns (response y) ∘ Issue.decode w) := by
  have z := obtained jobs A m g w ok
  refine ⟨?_,fun b hb => z.arithmetic _ (List.mem_append_right _ hb)⟩
  intro t ht
  obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp ht
  exact z.geometry t (List.mem_filterMap.mpr ⟨c,List.mem_append_right _ hc,eq⟩)

include ok hj in
theorem paid :
    Balanced (Channel.panel A m j)
      (Algebraic.columns (response y) ∘ Issue.decode w) :=
  (obtained jobs A m g w ok).arithmetic _
    (List.mem_append_left _ (List.mem_map_of_mem hj))

include ok ha hj in
theorem ternary :
    |(response y).P _ (j.lift w p) (seen w (word a.sites 3)) -
      dist (Survey.site a.sites.1) (Survey.site a.sites.2) * Real.log 3| ≤
      2*(1/((Channel.level A m:ℝ)+1)) := by
  rw [trit A m _ _ j (paid jobs A m g w ok j hj) p a ha]
  have mem : Channel.geometry a.sites 3 (Channel.level A m) ∈ (askAll jobs A m g).geometry :=
    List.mem_append_left _ (List.mem_map_of_mem ha)
  have h := Channel.marked w a.sites 3 (Channel.level A m) mem ok
  rw [Nat.cast_ofNat] at h
  refine h.trans ?_
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]) (by positivity)

end Signal
end ExactPrice.Payments.IssuedLevel
end
