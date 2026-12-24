-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Schedule.RampMassRestore
public import RH.Bounds.PrimePowers.Schedule.DirectCost

/-! Place the same sector at three scores. Its geometric column and reference are fixed. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampGeo.Split
open Activation Graded Gain Primes
variable {K : Subfield ℂ} [NumberField K]
    (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

private lemma degree_mix {X : Type} (e : X →₀ ℕ) (f g h : X → ℝ) {a : ℝ}
    (eq : ∀ x, (a+1)*f x = a*g x + h x) :
    (a+1)*e.sum (fun x n => n*f x) =
      a*e.sum (fun x n => n*g x) + e.sum (fun x n => n*h x) := by
  simp only [Finsupp.sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,mul_left_comm a,eq,mul_add]

omit [Fintype L] in
private lemma score_mix (z : ℝ) {a : ℝ} (f g h : S.I → ℝ)
    (eq : ∀ j, (a+1)*max (f j) 0 = a*max (g j) 0 + max (h j) 0)
    (d : Deg (Empty ⊕ Σ j, (S.masks j).Y) (S.bose V).I) :
    (a+1)*((S.lower f).bose V).score z d =
      a*((S.lower g).bose V).score z d + ((S.lower h).bose V).score z d := by
  let A := fun w => (S.lower w).bose V
  have shift (j : S.I) (x : ℝ) : (a+1)*(x-max (f j) 0) =
      a*(x-max (g j) 0)+(x-max (h j) 0) := by
    rw [mul_sub,eq]
    ring
  have row : ∀ x, (a+1)*((A f).row x).b = a*((A g).row x).b + ((A h).row x).b := by
    rintro (x|⟨j,u⟩)
    · cases x
    exact shift j _
  have tap : ∀ x, (a+1)*((A f).loc x).b = a*((A g).loc x).b + ((A h).loc x).b := by
    rintro (x|⟨j,q|⟨u,r⟩⟩)
    · cases x
    · exact shift j _
    · exact shift j _
  simp only [Bose.score,AddMonoidHom.coe_mk,ZeroHom.coe_mk,←mul_div_assoc,mul_sub]
  erw [degree_mix d.2 _ _ _ tap,degree_mix d.1 _ _ _ row]
  rw [←add_div,add_sub_add_comm]
  rfl

omit [NumberField K] [Fintype L] in
private lemma view_same (z : ℝ) (f g : S.I → ℝ) (m : ℕ)
    (d : Deg (Empty ⊕ Σ j, (S.masks j).Y) (S.bose V).I) :
    (pricedSectors i V (S.lower f) z).sectorView m d =
    (pricedSectors i V (S.lower g) z).sectorView m d := by
  have row : (pricedSectors i V (S.lower f) z).row = (pricedSectors i V (S.lower g) z).row := by
    funext x
    rcases x with x|⟨j,u⟩
    · cases x
    · rfl
  have tap : (pricedSectors i V (S.lower f) z).tap = (pricedSectors i V (S.lower g) z).tap := by
    funext x
    rcases x with x|⟨j,q|⟨u,r⟩⟩
    · cases x
    · rfl
    · rfl
  unfold Graded.sectorView Graded.degreeView
  rw [row,tap]
  rfl

omit [Fintype L] in
private lemma dummy_same (z : ℝ) (f : S.I → ℝ) :
    (S.lower f).dummy z = S.dummy z := by
  unfold Sensors.dummy
  exact Finset.sum_congr rfl fun j _ => RampMass.dummy_lower _ _ _

set_option maxHeartbeats 1600000 in
lemma rate_mix (z : ℝ) {θ : ℝ} (f g h : S.I → ℝ)
    (eq : ∀ j, (1+θ)*max (f j) 0 = max (g j) 0 + θ*max (h j) 0)
    (r : (pricedSectors i V (S.lower f) z).LiveTest) (u : Unified.Row K) :
    (1+θ)*point i V (S.lower f) z r u =
      point i V (S.lower g) z r u + θ*point i V (S.lower h) z r u := by
  simp only [point,dummy_same,evaluation]
  erw [view_same i V S z g f,view_same i V S z h f]
  let B := u.H (seen ((pricedSectors i V (S.lower f) z).sectorView r.val.1 r.val.2)
    ((pricedSectors i V (S.lower f) z).sector r.val.1 r.val.2))
  let P := fun w => (B + ((S.lower w).bose V).score z r.val.2) / r.val.1 - S.dummy z
  change (1+θ)*P f = P g + θ*P h
  have score := score_mix V S z (a:=θ) f h g
    (fun j => by rw [add_comm θ 1,eq,add_comm]) r.val.2
  rw [add_comm 1 θ]
  unfold P
  rw [mul_sub,mul_sub θ,←mul_div_assoc,←mul_div_assoc θ,mul_add,mul_add θ,score]
  ring

end RampGeo.Split
end
