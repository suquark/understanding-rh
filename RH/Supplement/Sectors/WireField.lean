module
public import RH.Supplement.Sectors.WireValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Mechanically cover all real endpoints in a specified box and all channel sizes up to N.
The endpoint printed by the program is rational. Real variables only occur in coverage. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.IssuedLevel
open Certified.RationalRead.LocalBound.FiniteDemand

open Channel

namespace Signal

open Real

def family (N m : ℕ) : List Ask :=
  (List.range N).flatMap fun k =>
    (WireSheet.lines m).map fun e => (⟨e,k+1,k.succ_pos⟩ : Ask)

def precision (N R r : ℕ) := R + (2*N+1)*(r+1)

variable (N R r : ℕ) (x z : Plane) (hx : WireSheet.inside R x) (hz : WireSheet.inside R z)
    (k : ℕ) (hk : 0 < k) (cap : k ≤ N)

noncomputable def probeAt (m : ℕ) (x z : Plane) (k : ℕ) (hk : 0 < k) : Ask :=
  ⟨(mesh m x,mesh m z),k,hk⟩

include hx hz cap in
theorem present :
    probeAt (precision N R r) x z k hk ∈ family N (precision N R r) := by
  let m := precision N R r
  have le : (R:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_add_right ..)
  have one : WireSheet.inside m x := fun i => (hx i).trans le
  have two : WireSheet.inside m z := fun i => (hz i).trans le
  obtain _|k := k
  · omega
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨_,List.mem_product.mpr ⟨WireSheet.listed one,WireSheet.listed two⟩,rfl⟩⟩

variable (jobs : List RationalRead.Job) (g : GroundInput)
    {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {y : Readings K}

def printAll := askAll jobs (family N (precision N R r)) (precision N R r) g

include hx hz cap in
theorem real_line (ok : fits w (printAll N R r jobs g) y)
    (j : RationalRead.Job) (hj : j ∈ jobs) (p : ↥j.primes) :
    let m := precision N R r
    |(charge j p (y ∘ Issue.decode w) (probeAt m x z k hk)).val -
      dist x z * log k| ≤ 1/((r:ℝ)+1) := by
  intro m
  have q := quote jobs (family N m) m g w ok j hj p _ (present N R r x z hx hz k hk cap)
  let A := Survey.site (mesh m x)
  let B := Survey.site (mesh m z)
  have diff : |dist A B - dist x z| ≤ 2*Watch.ε m := by
    have t := (abs_dist_sub_le x A z).trans (mesh_near m x)
    have s := (abs_dist_sub_le z B A).trans (mesh_near m z)
    rw [dist_comm z,dist_comm B] at s
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp t,abs_le.mp s]
  have lg : 0 ≤ log k := log_nonneg (by exact_mod_cast hk)
  have hi : log k ≤ N := by
    have u := log_le_sub_one_of_pos (show (0:ℝ) < k by exact_mod_cast hk)
    linarith only [u,show (k:ℝ) ≤ N by exact_mod_cast cap]
  have shift : |dist A B * log k - dist x z * log k| ≤ 2*Watch.ε m * N := by
    rw [← sub_mul,abs_mul,abs_of_nonneg lg]
    exact mul_le_mul diff hi lg (by unfold Watch.ε; positivity)
  have margin : ((2:ℝ)*N+1)*(r+1) ≤ m+1 := by
    unfold m precision
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) R]
  refine ((abs_sub_le _ (dist A B * log k) _).trans (add_le_add q shift)).trans ?_
  have small : ((2:ℝ)*N+1)/((m:ℝ)+1) ≤ 1/((r:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact margin
  unfold Watch.ε
  exact (show _ = ((2:ℝ)*N+1)/((m:ℝ)+1) by ring).trans_le small

end Signal
end ExactPrice.Payments.IssuedLevel
end
