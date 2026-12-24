-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Upper.DemandEntries
public import RH.Prices.Places.Sampling.JSample
public import RH.Bounds.Upper.DemandScale
public import RH.Prices.Places.Correction.WApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For each n issue one task with rate 2^n at the original sites.
The same characteristic-zero row gives the geometric bound for every n. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
open Window
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U : X → 𝓞 ℚ} {δ : ℝ}

structure Sheet (K : Subfield ℂ) [NumberField K] (p : ℕ) [Fact p.Prime] where
  Z : Kit K
  w : ℚ ≃+* K
  j : 𝓞 ℚ →+* K
  ρ : 𝓞 ℚ →+* ZMod p
  job : Unified.Task K
  v : ↥job.primes
  prime : v.val.resPrime.val = p

namespace Sheet
variable (b : Sheet K p)

def track (n : ℕ) : Probe.Track K :=
  ⟨b.v.val,fun _ => {b.job with rate := (2:ℚ)^n, rate_pos := by positivity},fun _ => b.v.property⟩

lemma at_rate (n : ℕ) : (b.track n).At (2^n) := by
  constructor
  · intro k
    change (2 : ℝ)^n ≤ (((2 : ℚ)^n : ℚ) : ℝ)
    simp
  · change Tendsto (fun _ : ℕ => (((2 : ℚ)^n : ℚ) : ℝ)) atTop (𝓝 ((2:ℝ)^n))
    simp

abbrev heat (n : ℕ) :=
  Probe.varying b.Z b.w (b.track n) (show (0:ℝ) < 2^n by positivity) (b.at_rate n)
abbrev pay (n : ℕ) (L : Layout Plane X) (T : X → 𝓞 ℚ) (u : ℕ × Unified.Row K) :=
  (b.heat n).real L (b.j ∘ T) u

lemma lower (n : ℕ) (L : Layout Plane X) (nz : b.ρ ∘ T ≠ 0) :
    ∀ᶠ u in Probe.series b.Z, 0 ≤ b.pay n L T u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have unit := Visit.unit b.j b.ρ b.v b.prime (r:=T i) hi
  have ne : (b.j ∘ T) i ≠ 0 := by
    intro h
    change b.j (T i) = 0 at h
    simp [h] at unit
  let Q := Layout.subsingle Plane Unit
  have incl : Q.Local L (fun _ => i) := fun j _ _ _ => L.refl j i
  let e := (b.heat n)
  have h : b.j ∘ T ≠ 0 := Function.ne_iff.mpr ⟨i,ne⟩
  filter_upwards [e.laws.pull (b.j ∘ T) incl,e.bounds.scalar _ ne] with u a c
  rw [read_of _ (Function.ne_iff.mpr ⟨(),ne⟩),read_of _ h,WithBot.coe_le_coe] at a
  change e.val u (PriceDescent.scalar Plane ne) ≤ _ at a
  unfold pay
  rw [e.on_live _ _ h]
  apply le_trans _ a
  rw [c,Heat.log_av]
  simp [track,unit]

/-- One estimate handles both integral lifts and differences that vanish modulo p. -/
lemma height (n : ℕ) (L : Layout Plane X) (nt : T ≠ 0) {c : ℝ}
    (bound : ∀ i, b.v.val.abv (b.j (T i)) ≤ exp c) (hd : 0 < δ) :
    ∀ᶠ u in Probe.series b.Z,
      b.pay n L T u ≤ u.2.H (ticket L (b.j ∘ T)) + δ + (2:ℝ)^n * c := by
  let x := Live.of L (b.j ∘ T) (faithful b.j nt)
  have h : Live.lower b.v.val.abv x ≤ c := by
    apply WithBot.coe_le_coe.mp
    rw [Live.lower_of]
    apply logSup_le
    intro i
    exact (logBot_mono (b.v.val.abv.nonneg (b.j (T i))) (bound i)).trans_eq (by
      rw [logBot_of_ne_zero (exp_pos c).ne',log_exp])
  have hp : (0:ℝ) < 2^n := by positivity
  filter_upwards [Probe.ceiling b.Z (b.track n) hp (b.at_rate n) x hd] with u e
  rw [pay,(b.heat n).on_live _ _ (faithful b.j nt)]
  exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp.le))

lemma original (n : ℕ) (L : Layout Plane X) (nt : T ≠ 0) (hd : 0 < δ) :
    ∀ᶠ u in Probe.series b.Z, b.pay n L T u ≤ u.2.H (ticket L (b.j ∘ T)) + δ := by
  simpa only [mul_zero,add_zero] using b.height n L nt (c:=0)
    (fun i => by rw [exp_zero]; exact integral b.j b.v (T i)) hd

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
