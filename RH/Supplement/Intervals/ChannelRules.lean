module
public import RH.Supplement.Intervals.ChannelError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Generate the actual requests for all selected primes together.
The caller supplies the endpoints, the alphabet sizes and the precision. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.Channel
open Certified.RationalRead.LocalBound.FiniteDemand

structure Ask where
  sites : Line
  k : ℕ
  pos : 0 < k

namespace Ask
variable (a : Ask) (m : ℕ)

def n := (2*ceiling a.sites+1)*(m+1)
def b := expo a.k (a.n m)
def precision := 2*(a.b m+1)

def rules {j : RationalRead.Job} (p : ↥j.primes) :=
  compare a.sites p a.pos (a.n m)
end Ask

variable (A : List Ask) (m : ℕ)
def level := (A.map fun a => a.precision m).foldr max 0

theorem high (a : Ask) (ha : a ∈ A) : a.precision m ≤ level A m := by
  induction A with
  | nil => cases ha
  | cons b B ih =>
    change a.precision m ≤ max (b.precision m) (level B m)
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_max_left ..
    exact le_max_of_le_right (ih h)

def panel (j : RationalRead.Job) : Issue.Panel :=
  ⟨j,j.order.flatMap (fun p => A.flatMap (fun a => a.rules m p)),A.map Ask.sites⟩

def requests : GroundInput :=
  ⟨A.map (fun a => geometry a.sites 3 (level A m)),[]⟩

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
    (u : Unified.Row K) (j : RationalRead.Job)
    (paid : Balanced (panel A m j) (Algebraic.columns u ∘ Issue.decode w))
    (p : ↥j.primes)

include paid in
theorem tested (a : Ask) (h : a ∈ A) :
    Works w (u.P _ (j.lift w p)) p (a.rules m p) := by
  intro t ht
  have tv := belongs a.sites p a.pos (a.n m) t ht
  let r := Algebraic.columns u ∘ Issue.decode w
  refine ⟨H r,tv,?_⟩
  have mem : t ∈ (panel A m j).localRules := by
    refine List.mem_flatMap.mpr ⟨p,?_,List.mem_flatMap.mpr ⟨a,h,ht⟩⟩
    simp [RationalRead.Job.order]
  have good := paid.tests t mem
  change t.test.loss t.v.val.val (H r) (P j r t.v) ≤ 0 at good
  rw [tv] at good ⊢
  exact good

include paid in
theorem trit (a : Ask) (h : a ∈ A) :
    u.P _ (j.lift w p) (seen w (word a.sites 3)) =
    u.H (Raw.edge K (Survey.site a.sites.1) (Survey.site a.sites.2) (Fin 3)).obj := by
  have eq : seen w (wire a.sites) = seen w (word a.sites 3) :=
    (gridWire_eq w a.sites.1 a.sites.2).trans (named w a.sites 3).symm
  rw [← show seen w (word a.sites 3) = _ from named w a.sites 3,← eq]
  exact paid.wires a.sites (List.mem_map_of_mem h) p

end ExactPrice.Payments.Channel
end
