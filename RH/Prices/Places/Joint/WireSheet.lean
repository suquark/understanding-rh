-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Joint.WireBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mark and wire charge are submitted together. Every prime
therefore reads the same global price. A rational interval for length
is sufficient even if the endpoints coincide. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.WireSheet
open Certified.RationalRead.LocalBound.FiniteDemand

def sides (e : Line) (i : Fin 2) : Watch.Grid := if i = 0 then e.1 else e.2

def geometry (e : Line) (k m : ℕ) := Request.mark (sides e) k m

variable {K : Subfield ℂ} (w : ℚ ≃+* K)

def form (jobs : List RationalRead.Job) (es : List Line) (m : ℕ) : GroundInput :=
  ⟨es.map (fun e => geometry e 2 m),jobs.map (fun j => ⟨j,[],es⟩)⟩

variable [NumberField K] {jobs : List RationalRead.Job} {es : List Line}
    {j : RationalRead.Job} {e : Line} (m : ℕ) (hj : j ∈ jobs) (he : e ∈ es)
    (x : Unified.Row K) (ok : Meets (form jobs es m) (Algebraic.columns x ∘ Issue.decode w))

include hj he ok in
theorem charged (p : ↥j.primes) :
    ((j.task w).rate : ℝ) * x.P _ (j.lift w p) (segment K (Survey.site e.1, Survey.site e.2)) =
    x.H (segment K (Survey.site e.1, Survey.site e.2)) := by
  rw [← gridWire_eq w]
  rw [mul_comm, ← eq_div_iff (j.task w).rate_real.ne']
  exact (ok.arithmetic _ (List.mem_map_of_mem hj)).wires _ he p

include hj he ok in
theorem marked (p : ↥j.primes) :
    |((j.task w).rate : ℝ) * x.P _ (j.lift w p) (segment K (Survey.site e.1, Survey.site e.2)) -
      dist (Survey.site e.1) (Survey.site e.2) * Real.log 2| ≤
      (1/((m:ℝ)+1)) * Real.log 2 := by
  rw [charged w m hj he x ok]
  have cmd : (geometry e 2 m).emit = some (Request.markRow (sides e) 2 m) := rfl
  have t := ok.geometry _ (List.mem_filterMap.mpr
    ⟨geometry e 2 m,List.mem_map_of_mem he,cmd⟩)
  exact Request.marked w (Equiv.refl (Fin 2)) (sides e) m x.H t

open Real
include hj ok in
theorem mesh_bound (a b : Plane) (q : (mesh m a,mesh m b) ∈ es) (p : ↥j.primes) :
    |((j.task w).rate : ℝ) * x.P _ (j.lift w p) (segment K
      (Survey.site (mesh m a),Survey.site (mesh m b))) -
      dist a b * log 2| ≤ 6*Watch.ε m := by
  let A := Survey.site (mesh m a)
  let B := Survey.site (mesh m b)
  have h := marked w m hj q x ok p
  have diff : |dist A B - dist a b| ≤ 2*Watch.ε m := by
    have t := (abs_dist_sub_le a A b).trans (mesh_near m a)
    have s := (abs_dist_sub_le b B A).trans (mesh_near m b)
    rw [dist_comm b,dist_comm B] at s
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp t,abs_le.mp s]
  have hl : log 2 ≤ 2 := by linarith only [log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)]
  have hp : 0 ≤ Watch.ε m := by unfold Watch.ε; positivity
  have cost := mul_le_mul_of_nonneg_left hl hp
  have l : |dist A B * log 2 - dist a b * log 2| ≤ 4*Watch.ε m := by
    rw [← sub_mul,abs_mul,abs_of_pos (log_pos (by norm_num : (1:ℝ)<2))]
    exact (mul_le_mul diff hl (log_pos (by norm_num : (1:ℝ)<2)).le (by positivity)).trans_eq (by ring)
  exact ((abs_sub_le _ _ _).trans (add_le_add (h.trans cost) l)).trans_eq (by ring)

include hj in
theorem box_bound (z : Meets (form jobs (lines m) m) (Algebraic.columns x ∘ Issue.decode w))
    {a b : Plane} (ha : inside m a) (hb : inside m b) (p : ↥j.primes) :
    |((j.task w).rate : ℝ) * x.P _ (j.lift w p) (segment K
      (Survey.site (mesh m a),Survey.site (mesh m b))) -
      dist a b * log 2| ≤ 6*Watch.ε m :=
  mesh_bound w m hj x z a b (List.mem_product.mpr ⟨listed ha,listed hb⟩) p

end ExactPrice.Payments.WireSheet
end
