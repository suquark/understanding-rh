-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Balance.TermPrices
public import RH.Bounds.PrimePowers.Transfer.TermStart

/-! Repricing changes only the sector score. The integer column and
the externally specified task are unchanged at every prime. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical

open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampGeo.Split
open Activation Graded Gain Primes
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    {D : Finset Nat.Primes} {M t z : ℝ} {δ : ℚ}
    {J : Type*} {Y : J → Unified.Row K → ℝ}

theorem offer_score {a : D → ListOf S} {b : ListOf S}
    (_hm : M = D.card) (_one : 1 ≤ M)
    (avg : Average S a b M) (same : ∀ p, (repriced S (a p)).dummy z = (repriced S b).dummy z)
    (T : Sensors (𝓞 ℚ) L) (eq : T = repriced S b)
    (hot : ∀ (p : D) (r : (pricedSectors i V (repriced S (a p)) z).LiveTest) (P : Probe.Column K),
      Costs (Probe.series Z)
        (fun _ : Unit => localOnTask i V (repriced S (a p)) D z (t/z) r p P)
        (fun j u => Y j u.2) (2*(δ:ℝ))) :
    ∃ bp : ↥D → Deg (Empty ⊕ (Σ j, (T.masks j).Y)) (T.bose V).I →+ ℝ,
      (∀ d, ∑ p, bp p d = M * (T.bose V).score z d) ∧
      ∀ (p : D) (r : (pricedSectors i V T z).LiveTest) (P : Probe.Column K),
        Costs (Probe.series Z) (fun _ : Unit => fun u =>
          ((original i V T z r).onTask P D (t/z) p u + bp p r.val.2)/r.val.1 - T.dummy z)
          (fun j u => Y j u.2) (2*(δ:ℝ)) := by
  subst T
  refine ⟨fun p => ((repriced S (a p)).bose V).score z,score_average S V z avg,?_⟩
  intro p r P
  rw [← original_eq S V i (a p) b z r,←same p]
  exact hot p r P

end RampGeo.Split
