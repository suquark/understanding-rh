-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Schedule.TermNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

/-! For one requested sector use its own integer column as the task.
Every prime is read on that task. A finite union of lists then gives a
common geometric reply, chosen after the price row. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampTerminal
open Activation Graded Gain Primes Panel
variable {K : Subfield ℂ} [NumberField K]
    (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

private lemma flatten {Ω : Type*} {β α : Type} {G : Filter Ω} {A : α → Ω → ℝ}
    {Y : β → Ω → ℝ} {s : Finset Nat.Primes} {M D c e : ℝ}
    (hm : M=s.card) (hM : 0 < M)
    (run : ∀ j, ∀ δ : ℝ, 0 < δ → ∃ f : ↥s → Ω → ℝ,
      (∀ p, Costs G (fun _ : Unit => fun u => f p u - D) Y e) ∧
      ∀ᶠ u in G, M*(A j u + D) ≤ (∑ p, f p u) + c + δ) :
    Costs G A Y ((M*e+c)/M) := by
  intro r ε pe
  obtain ⟨f,hot,pay⟩ := run r _ (mul_pos hM (half_pos pe))
  choose H ha using fun p => hot p () (ε/2) (half_pos pe)
  let cases := Finset.univ.biUnion H
  refine ⟨cases, ?_⟩
  filter_upwards [pay,eventually_all.mpr ha] with u mult hs
  have ne : Nonempty ↥s := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe]
    rw [hm] at hM
    exact_mod_cast hM)
  choose a ha ask using hs
  have mem (p : s) : a p ∈ cases := Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,ha p⟩
  obtain ⟨j,hj,best⟩ := Finset.exists_max_image cases (fun j => Y j u)
    ⟨_,mem (Classical.choice ne)⟩
  refine ⟨j,hj,?_⟩
  have sum : (∑ p : s, f p u) ≤ ∑ _p : s, (Y j u + e + ε/2 + D) := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact sub_le_iff_le_add.mp ((ask p).trans
      (add_le_add_left (add_le_add_left (best (a p) (mem p)) _) _))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,←hm] at sum
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀' hM]
  linarith only [mult,sum]

/-- Normalize one sector by its length, using the score from that very sector. -/
theorem per_copy {P : Type} [Fintype P] {M τ δ n H c C x : ℝ} {y p : P → ℝ}
    (hn : 0 < n) (mass : τ*c ≤ τ*(n*C)+(∑ j, p j)-M*x)
    (pay : M*H ≤ (∑ j, y j) + τ*c + n*δ) :
    M*((H+x)/n) ≤ (∑ j, (y j+p j)/n) + τ*C + δ := by
  rw [←Finset.sum_div, Finset.sum_add_distrib]
  field_simp
  linarith only [pay,mass]

open PriceDescent.Window
variable [PrimeBase K] {s : Finset Nat.Primes} {W M t z e : ℝ}

set_option maxHeartbeats 720000 in
theorem payment (h R : S.I → ℝ) (hb : ∀ j, 0 ≤ h j + R j)
    (hz : ∀ j l (v : InfinitePlace ℚ), v (S.z j l) ≤ exp (h j))
    (hm : M = s.card) (hM : 0 < M) (ht : 0 < t) (heat : 0 < z)
    (bp : ↥s → scoreType V S) (same : ∀ d, ∑ p, bp p d = M * (S.bose V).score z d)
    (a : (pricedSectors i V S z).LiveTest) {δ : ℝ} (pd : 0 < δ) :
    let P := original i V S z a
    ∀ᶠ u in Probe.series Z, M*(damped i V S h R W (t/M) z a u.2 + S.dummy z) ≤
      (∑ p : ↥s, (P.term s (t/z) p u + bp p a.val.2)/a.val.1) +
        t/z*Arch.sensorCost S R W + δ := by
  intro P
  have tau := div_pos ht heat
  have pos : 0 < (a.val.1 : ℝ) := Nat.cast_pos.mpr a.prop.1
  have mass := Probe.mass_bound i s ((S.bose V).graded 1).coeff M (t/z) tau
    (shiftTable i V S h R W (t/M) z) (integer_coeff i (S.bose V) z) bp
    (Arch.sensorCost S R W) (estimate i V S h R hz hM ht heat bp same)
    a.val.1 a.val.2 a.prop.2
  filter_upwards [P.pay s (t/z) Z tau (mul_pos pos pd)] with u pay
  rw [←hm] at pay
  rw [←read_shift i V S (W:=W) h R hb (div_pos ht hM).le a]
  exact per_copy (p:=fun j => bp j a.val.2) (y:=fun j => P.term s (t/z) j u) pos mass pay

theorem relay (h R : S.I → ℝ) (hb : ∀ j, 0 ≤ h j + R j)
    (hz : ∀ j l (v : InfinitePlace ℚ), v (S.z j l) ≤ exp (h j))
    (hm : M = s.card) (hM : 0 < M) (ht : 0 < t) (heat : 0 < z)
    {β : Type} {Y : β → Unified.Row K → ℝ}
    (bp : ↥s → scoreType V S) (same : ∀ d, ∑ p, bp p d = M * (S.bose V).score z d)
    (hot : ∀ (p : s) (a : (pricedSectors i V S z).LiveTest) (P : Probe.Column K),
      Costs (Probe.series Z) (fun _ : Unit => fun u =>
        ((original i V S z a).onTask P s (t/z) p u + bp p a.val.2)/a.val.1 - S.dummy z)
        (fun j u => Y j u.2) e) :
    Costs (plus Z) (damped i V S h R W (t/M) z) Y
      ((M*e + t/z*Arch.sensorCost S R W)/M) := by
  apply (Probe.same_cost Z).mp
  apply flatten (D:=S.dummy z) hm hM
  intro a δ pd
  let P := original i V S z a
  exact ⟨fun p u => (P.term s (t/z) p u + bp p a.val.2)/a.val.1,
    fun p => hot p a P, payment Z i V S h R hb hz hm hM ht heat bp same a pd⟩

end RampTerminal
end
