module
public import RH.Bounds.PrimePowers.Sector.SectorAims
import all RH.Bounds.PrimePowers.Sensors.Bose
import all RH.Bounds.PrimePowers.Sensors.Cost
public import RH.Bounds.Demand.FiniteMeans
import all RH.Bounds.PrimePowers.Sensors.Sensor

/-! Convert local upper bounds into an estimate for the damped parent.
The parent can request any nonzero sector. The finite right menu is the
product of the separate choices provided in advance by the children. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable [PrimeBase K] (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

theorem sector_pay (s : Finset Nat.Primes) {t : ℝ} (r : (pricedSectors i V S t).LiveTest) (a : (Empty ⊕ (Σ j, (S.masks j).Y)) → ℝ) (b : (S.bose V).I → ℝ)
    {y : ℝ} (hg : ∀ v j l, Real.exp (-y) ≤ 1 -
      MvPolynomial.l1 (Arch.normIntegral v) (Arch.radius ∘ a) ((S.bose V).tap j l) * Real.exp (-b j))
    {M c τ : ℝ} (hm : M = s.card) (hτ : τ = M*c/t) (ht : 0 < τ)
    {δ : ℝ} (ep : 0 < δ) :
    ∀ᶠ u in Probe.series Z,
      M * seenRate i (Arch.damp (S.bose V) a b c) t r.val.1 r.val.2 u.2 ≤
        (∑ p : ↥s, (localRate i V S s t τ r p u + S.dummy t))
        + τ*((Nat.card L:ℝ) + Nat.card (S.bose V).I*y) + δ := by
  let T := S.bose V
  let f := i.comp (algebraMap (𝓞 ℚ) ℚ)
  let neg := ((Arch.damp T a b c).map f).graded t 1
  simp only [localRate,sub_add_cancel]
  refine Probe.burn Z i s (T.graded 1 1).coeff _ _ (Arch.table_bound T a b hg)
    M τ hm ht neg (integer_coeff i T t) r.val.1 r.prop.1 r.val.2 r.prop.2 ep (T.score t r.val.2) ?_
  change M * (T.score t r.val.2 - (Arch.damp T a b c).score t r.val.2) = _
  erw [Arch.score_damp T a b r.val.2 c t,hτ]
  ring

def weight (W : ℝ) :=
  (Nat.card L:ℝ) + Nat.card (S.bose V).I * (2*W+4)

def damped (h R : S.I → ℝ) (W m z : ℝ)
    (r : (pricedSectors i V S z).LiveTest) (u : Unified.Row K) :=
  seenRate i ((S.damp (fun j => m * (h j + R j)) (fun j => m * exp (-R j))
    (fun _ => m * exp (-W))).bose V)
    z r.val.1 r.val.2 u - S.dummy z

set_option maxHeartbeats 550000 in
theorem relay (h R : S.I → ℝ)
    (hb : ∀ j, 0 ≤ h j + R j)
    (hz : ∀ j l (v : InfinitePlace ℚ), v (S.z j l) ≤ exp (h j))
    (hr : ∀ j, 0 ≤ R j) {W : ℝ} (upper : ∀ j, R j ≤ W)
    {M t z e : ℝ} (hm : M = s.card) (hM : 0 < M) (ht : 0 < t) (heat : 0 < z)
    {δ : ℚ} (_ep : 0 < δ) (cool : t/z ≤ (δ:ℝ))
    {J : s → Type*} {Y : ∀ p, J p → Unified.Row K → ℝ}
    (hot : arrows Z i V S s t z e Y) :
    Costs (plus Z) (damped i V S h R W (t/M) z) (Costs.mean M Y)
      ((M*e + t/z * weight V S W + (δ:ℝ))/M) := by
  apply (Probe.same_cost Z).mp
  intro r ε pe
  choose A ha using fun p => hot p r ε pe
  let cases := Finset.univ.image (fun a : ∀ p, ↥(A p) => fun p => (a p).val)
  refine ⟨cases, ?_⟩
  have pay := sector_pay Z i V S s r (Arch.rowBudget S h R) (Arch.tapBudget S h R W)
    (y:=2*W+4) (Arch.tap_spare S V h R hz hr upper) (c:=t/M)
    hm
    (show t/z = M * (t/M) / z by rw [mul_div_cancel₀ _ hM.ne']) (div_pos ht heat)
    (div_pos ht heat)
  filter_upwards [pay,eventually_all.mpr ha] with u mult hs
  choose a ha ask using hs
  refine ⟨a, Finset.mem_image.mpr ⟨fun p => ⟨a p,ha p⟩, Finset.mem_univ _, rfl⟩,?_⟩
  let q (p : s) := Y p (a p) u.2 + e + ε + S.dummy z
  have sum : (∑ p : s, (localRate i V S s z (t/z) r p u + S.dummy z)) ≤ ∑ p, q p :=
    Finset.sum_le_sum fun p _ => add_le_add_left (ask p) _
  have paid := mult.trans (add_le_add (add_le_add_left sum _) cool)
  unfold q at paid
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul,←hm] at paid
  have eq : Arch.damp (S.bose V) (Arch.rowBudget S h R) (Arch.tapBudget S h R W) (t/M) =
      (S.damp (fun j => t/M * (h j + R j)) (fun j => t/M * exp (-R j))
        (fun _ => t/M * exp (-W))).bose V := Arch.damp_bose S V h R W hb _ (div_pos ht hM).le
  have congruent (X : Type) [Finite X] (A E : Bose (𝓞 ℚ) L X) (p : A = E)
      (d : Deg X A.I) (e : Deg X E.I) (dp : HEq d e) :
      seenRate i A z r.val.1 d u.2 = seenRate i E z r.val.1 e u.2 := by
    subst E
    rw [eq_of_heq dp]
  unfold damped Costs.mean weight
  refine (congrArg (· - S.dummy z) (congruent _ _ _ eq r.val.2 r.val.2 HEq.rfl).symm).le.trans ?_
  rw [←add_div,←sub_le_iff_le_add,le_div_iff₀' hM]
  linarith only [paid]

end Certified.RationalRead.LocalBound.FiniteDemand
end
