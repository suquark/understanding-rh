module
public import RH.Bounds.PrimePowers.Balance.SectorRelay
public import RH.Bounds.PrimePowers.Schedule.SectorCaps
public import RH.Bounds.PrimePowers.Gain.Slices
import all RH.Bounds.PrimePowers.Gain.Slices

/-! One finite upper block. Both the old reading and the readings on
either side of the shift can have infinitely many possible sectors.
Only finite lists have to be selected for any fixed request. -/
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

open Gain Run

structure Floor (L : Type) [Fintype L] where
  family : Sensors (𝓞 ℚ) L
  h : family.I → ℝ
  R : family.I → ℝ
  W : ℝ
  hb : ∀ j, 0 ≤ h j + R j
  hz : ∀ j l (v : InfinitePlace ℚ), v (family.z j l) ≤ exp (h j)
  hr : ∀ j, 0 ≤ R j
  bound : ∀ j, R j ≤ W

set_option maxHeartbeats 650000 in
theorem lift_step (A : Floor L)
    {X : Type*} {F : X → Unified.Row K → ℝ}
    {I : s → Type*} {E : ∀ p, I p → Unified.Row K → ℝ}
    {M t z U η : ℝ} (hm : M = s.card) (hM : 0 < M) (ht : 0 < t) (heat : 0 < z)
    {δ : ℚ} (ep : 0 < δ) (cool : t/z ≤ (δ:ℝ)) (fee : M*(δ:ℝ) = t*(η/8))
    (cost : t/z * weight V A.family A.W ≤ t*(η/4))
    (cold : Costs (plus Z) F (damped i V A.family A.h A.R A.W (t/M) z) (t/M*U+δ))
    (hot : arrows Z i V A.family s t z (4*δ) E) :
    Costs (plus Z) F (Costs.mean M E) (t*(U+η)/M) := by
  have row := relay Z i V _ A.h A.R A.hb A.hz A.hr A.bound hm hM ht heat ep cool hot
  refine (cold.trans row).mono ?_
  have one : 1 ≤ M := by
    rw [hm] at hM ⊢
    exact_mod_cast Nat.succ_le_of_lt (show 0 < s.card by exact_mod_cast hM)
  have pos : 0 ≤ (δ:ℝ) := by positivity
  rw [le_div_iff₀' hM, mul_add M, mul_div_cancel₀ _ hM.ne',mul_add M,
    ← mul_assoc M,mul_div_cancel₀ _ hM.ne']
  linarith only [fee,cost,mul_le_mul_of_nonneg_right one pos]

set_option maxHeartbeats 700000 in
theorem reach (s : Finset Nat.Primes)
    {I : Type*} (old : I → Unified.Row K → ℝ)
    {J : (s → ℕ) → Type*} (Y : ∀ b, J b → Unified.Row K → ℝ)
    {R : Set (s → ℝ)} {P G τ U M D r z : ℝ}
    (hr : 0 < r) (sub : ∀ x : s → ℝ, ‖x‖ ≤ 2*r → x ∈ R) (hp : 0 < P)
    (hD : 0 ≤ D) (count : M = s.card) (hm : 0 < M)
    (hg : 0 < G) (hτ : 0 < τ) (hu : 0 ≤ U)
    (j : ℕ) (q : ℚ) (large : need P G τ M D r (τ*slice j) ≤ q)
    (heat : 0 < z) :
    let t := stride P M τ q
    let η := τ*(slice j:ℝ)/2/P
    let δ := allowance j (steps q) / 2
    t/z ≤ (δ:ℝ) →
    (∀ b, age b = steps q → shift t G M b ∈ R → Costs (plus Z) (Y b) old 0) →
    (∀ b, age b < steps q → shift t G M b ∈ R → Costs (plus Z) (Y b) old D) →
    (∀ b, Base R t G M (steps q) b → ∃ A : Floor L,
      t/z * weight V A.family A.W ≤ t*(η/4) ∧
      Costs (plus Z) (Y b) (damped i V A.family A.h A.R A.W (t/M) z) (t/M*U+δ) ∧
      arrows Z i V A.family s t z (4*δ) (fun p => Y (touch b p))) →
    Costs (plus Z) (Y 0) old ((P*U+τ*slice j)/τ) := by
  intro t η δ cool tail cap choices
  have eps : 0 < τ*(slice j:ℝ) := mul_pos hτ (slice_pos j)
  have ht : 0 < t := stride_pos hp hm hτ q
  have ep : 0 < δ := half_pos (allocation hp hτ hm j q).1
  have fee : M*(δ:ℝ) = t*(η/8) := by
    have eq := (allocation hp hτ hm j q).2
    change (allowance j (steps q):ℝ) = t*(η/2)/M/2 at eq
    unfold δ
    rw [Rat.cast_div,Rat.cast_ofNat,eq]
    field_simp
    ring
  have cards : (Fintype.card ↥s : ℝ) = M := by simp [count]
  refine Costs.walk Y hr sub hp hD cards hm hg hτ hu eps large tail cap ?_
  intro b hb
  obtain ⟨A,cost,cold,hot⟩ := choices b hb
  exact lift_step Z i V A count hm ht heat ep cool fee cost cold hot

end Certified.RationalRead.LocalBound.FiniteDemand
end
