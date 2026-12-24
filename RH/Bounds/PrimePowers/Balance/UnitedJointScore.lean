-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Balance.SectorRelay
public import RH.Bounds.PrimePowers.Schedule.RampMassRestore

/-! A change of intercepts leaves the labelled coefficient array,
its sites and the set of nonzero sectors fixed. It acts linearly on
the score of each sector. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampGeo.Split
open Activation Graded Gain Primes

structure Prices (t : Tent) where
  head : t.I → ℝ
  row : ℝ
  side : t.J → ℝ
  neg : ∀ i, head i < 0
  upper : ∀ i, head i < row
  lower : ∀ i, side i < row

def Prices.tent {t : Tent} (a : Prices t) : Tent :=
  {t with
    head := fun i => ⟨(t.head i).a,a.head i⟩
    row := ⟨t.row.a,a.row⟩
    side := fun j => ⟨(t.side j).a,a.side j⟩
    head_neg := a.neg
    head_lt := a.upper
    side_lt := a.lower}

def Prices.fixed (t : Tent) : Prices t :=
  ⟨fun i => (t.head i).b, t.row.b, fun i => (t.side i).b, t.head_neg,t.head_lt,t.side_lt⟩

variable {L : Type} (S : Sensors (𝓞 ℚ) L)
abbrev ListOf := ∀ j, Prices (S.tent j)
def repriced (a : ListOf S) : Sensors (𝓞 ℚ) L := {S with tent := fun j => (a j).tent}

variable {I : Type} [Fintype I] {M : ℝ}
def Average (a : I → ListOf S) (b : ListOf S) (M : ℝ) :=
  ∀ j, (∑ p, (a p j).row) = M * (b j).row ∧
    (∀ i, (∑ p, (a p j).head i) = M * (b j).head i) ∧
    ∀ i, (∑ p, (a p j).side i) = M * (b j).side i

variable (V : View Plane L)

private lemma by_degree {X : Type} (e : X →₀ ℕ) (f : I → X → ℝ) (g : X → ℝ)
    (h : ∀ x, (∑ p, f p x) = M * g x) :
    (∑ p, e.sum (fun x n => n*f p x)) = M * e.sum (fun x n => n*g x) := by
  rw [Finsupp.sum]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [←Finset.mul_sum,h x,mul_left_comm]

lemma score_average (z : ℝ) {a : I → ListOf S} {b : ListOf S} (h : Average S a b M)
    (d : Deg (Empty ⊕ Σ j, (S.masks j).Y) (S.bose V).I) :
    ∑ p, ((repriced S (a p)).bose V).score z d = M * ((repriced S b).bose V).score z d := by
  have row (x : Empty ⊕ Σ j, (S.masks j).Y) :
      ∑ p, (((repriced S (a p)).bose V).row x).b = M * (((repriced S b).bose V).row x).b := by
    rcases x with x|⟨j,u⟩
    · cases x
    · exact (h j).1
  have tap (x : (S.bose V).I) :
      ∑ p, (((repriced S (a p)).bose V).loc x).b = M * (((repriced S b).bose V).loc x).b := by
    rcases x with x|⟨j,x⟩
    · cases x
    rcases x with i|⟨u,i⟩
    · exact (h j).2.1 i
    · exact (h j).2.2 i
  simp only [Bose.score,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,←mul_div_assoc,mul_sub]
  congr 2
  · exact by_degree d.2 (fun p x => (((repriced S (a p)).bose V).loc x).b)
      (fun x => (((repriced S b).bose V).loc x).b) tap
  · exact by_degree d.1 (fun p x => (((repriced S (a p)).bose V).row x).b)
      (fun x => (((repriced S b).bose V).row x).b) row

variable {K : Subfield ℂ} [Fintype L]
    (i : ℚ →+* K)

private lemma same_column {X J : Type} [Finite X] [Finite J]
    (a : L → Deg X J → 𝓞 ℚ) (A B : Graded K L X J)
    (ca : A.coeff = fun l d => i (a l d)) (cb : B.coeff = fun l d => i (a l d))
    (n : ℕ) (d : Deg X J) (na : A.sector n d ≠ 0) (nb : B.sector n d ≠ 0)
    (labels : A.label = B.label) (row : A.row = B.row) (tap : A.tap = B.tap) :
    Probe.sector i a A ca n d na = Probe.sector i a B cb n d nb := by
  cases A
  cases B
  dsimp at ca cb labels row tap
  subst_vars
  rfl

set_option maxHeartbeats 650000 in
lemma original_eq (a b : ListOf S) (z : ℝ)
    (r : (pricedSectors i V (repriced S b) z).LiveTest) :
    original i V (repriced S a) z r = original i V (repriced S b) z r := by
  let C := ((repriced S b).bose V)
  refine same_column i (C.graded 1).coeff (pricedSectors i V (repriced S a) 1)
    (pricedSectors i V (repriced S b) 1) (integer_coeff i _ 1) (integer_coeff i _ 1)
    r.val.1 r.val.2 r.prop.2 r.prop.2 rfl ?_ ?_
  · funext x
    rcases x with x|⟨j,k⟩
    · cases x
    · rfl
  · funext x
    rcases x with x|⟨j,x⟩
    · cases x
    rcases x with k|⟨u,k⟩ <;> rfl

end RampGeo.Split
end
