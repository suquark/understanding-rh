-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Balance.TermJointPrice

/-! Attach the two price tables to the two local comparisons. The
caller supplies only offsets, their means and the local inequalities. -/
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
  (Z : Kit K) (i : ℚ →+* K) {L : Type} [Fintype L] (V : View Plane L)
  (S : Sensors (𝓞 ℚ) L) {D : Finset Nat.Primes} {M t z : ℝ} {δ : ℚ}
  {J : Type*} {Y : J → Unified.Row K → ℝ}

abbrev Scoreable (D : Finset Nat.Primes) (M t z : ℝ) (δ : ℚ)
    {J : Type*} (Y : J → Unified.Row K → ℝ) :=
  ∃ bp : ↥D → Deg (Empty ⊕ (Σ j, (S.masks j).Y)) (S.bose V).I →+ ℝ,
    (∀ d, ∑ p, bp p d = M * (S.bose V).score z d) ∧
    ∀ (p : D) (r : (pricedSectors i V S z).LiveTest) (P : Probe.Column K),
      Costs (Probe.series Z) (fun _ : Unit => fun u =>
        ((original i V S z r).onTask P D (t/z) p u + bp p r.val.2)/r.val.1 - S.dummy z)
        (fun j u => Y j u.2) (2*(δ:ℝ))

variable {P₁ P₂ : ℝ} {N₁ N₂ : ℕ}
  {T U : Sensors (𝓞 ℚ) L}
  {lo₁ hi₁ : T.I → ℝ} {lo₂ hi₂ : U.I → ℝ}
  {B₁ : ∀ j, Grid N₁ (lo₁ j) (hi₁ j)} {B₂ : ∀ j, Grid N₂ (lo₂ j) (hi₂ j)}
  (plans₁ : ∀ j, Plan (T.tent j) (B₁ j) P₁) (plans₂ : ∀ j, Plan (U.tent j) (B₂ j) P₂)

theorem offer_short (θ : D → Values plans₁) (θ₀ : Values plans₁) (hm : M = D.card)
    (one : 1 ≤ M) (mean : ∀ j k, (∑ p, (θ p j).val k) = M * (θ₀ j).val k)
    (hot : ∀ (p : D) (r : (pricedSectors i V (S ++ group plans₁ (θ p)) z).LiveTest)
      (P : Probe.Column K), Costs (Probe.series Z)
        (fun _ : Unit => localOnTask i V (S ++ group plans₁ (θ p)) D z (t/z) r p P)
        (fun j u => Y j u.2) (2*(δ:ℝ))) :
    Scoreable Z i V (S ++ group plans₁ θ₀) D M t z δ Y := by
  have avg := balance S plans₁ θ θ₀ (by simp [hm]) mean
  refine offer_score Z i V _ hm one avg
    (fun p => (dummy_eq S plans₁ (θ p) z).trans (dummy_eq S plans₁ θ₀ z).symm)
    _ (priced_eq S plans₁ θ₀).symm ?_
  intro p
  rw [priced_eq]
  exact hot p

theorem offer_paired (θ : D → Values plans₁) (φ : D → Values plans₂)
    (θ₀ : Values plans₁) (φ₀ : Values plans₂) (hm : M = D.card) (one : 1 ≤ M)
    (mean₁ : ∀ j k, (∑ p, (θ p j).val k) = M * (θ₀ j).val k)
    (mean₂ : ∀ j k, (∑ p, (φ p j).val k) = M * (φ₀ j).val k)
    (hot : ∀ (p : D) (r : (pricedSectors i V
      (S ++ (group plans₁ (θ p) ++ group plans₂ (φ p))) z).LiveTest)
      (P : Probe.Column K), Costs (Probe.series Z)
        (fun _ : Unit => localOnTask i V (S ++ (group plans₁ (θ p) ++ group plans₂ (φ p)))
          D z (t/z) r p P)
        (fun j u => Y j u.2) (2*(δ:ℝ))) :
    Scoreable Z i V (S ++ (group plans₁ θ₀ ++ group plans₂ φ₀)) D M t z δ Y := by
  have avg := balance_pair S plans₁ plans₂ θ φ θ₀ φ₀ (by simp [hm]) mean₁ mean₂
  refine offer_score Z i V _ hm one avg
    (fun p => (dummy_pair S plans₁ plans₂ (θ p) (φ p) z).trans
      (dummy_pair S plans₁ plans₂ θ₀ φ₀ z).symm)
    _ (priced_pair S plans₁ plans₂ θ₀ φ₀).symm ?_
  intro p
  rw [priced_pair]
  exact hot p

end RampGeo.Split
