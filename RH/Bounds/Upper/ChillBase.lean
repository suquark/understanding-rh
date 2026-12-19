module
public import RH.Bounds.Upper.DemandEntries
public import RH.Prices.Places.Sampling.JSample
public import RH.Bounds.Replay.ThinBook
public import RH.Prices.Places.Correction.WApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the original prime and task fixed. Scaled integral lifts are
read in the same characteristic-zero table as the upper comparison. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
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

def track : Probe.Track K := ⟨b.v.val,fun _ => b.job,fun _ => b.v.property⟩
abbrev base := Probe.varying b.Z b.w b.track
abbrev heat (n : ℕ) := Heat.family b.v.val.isNonarchimedean
  (show (0:ℝ) < 2^n by positivity) b.base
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
  simp [unit]

/-- Compare the required scale directly to the original integral lift. -/
lemma original (n : ℕ) (L : Layout Plane X) (nt : T ≠ 0) (hd : 0 < δ) :
    ∀ᶠ u in Probe.series b.Z, b.pay n L T u ≤ u.2.H (ticket L (b.j ∘ T)) + δ := by
  let x := Live.of L (b.j ∘ T) (faithful b.j nt)
  have h : Live.lower b.v.val.abv x ≤ 0 := by
    apply WithBot.coe_le_coe.mp
    rw [Live.lower_of]
    apply logSup_le
    intro i
    simpa only [Function.comp_apply, logBot_one, WithBot.coe_zero] using logBot_mono
      (b.v.val.abv.nonneg (b.j (T i))) (integral b.j b.v (T i))
  have hp : (0:ℝ) < 2^n := by positivity
  have le : a n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have move := b.base.integral (L.map (a n • ·)) (b.j ∘ T) (faithful b.j nt)
    (fun i => integral b.j b.v (T i)) (pos n) le (div_pos (half_pos hd) hp)
  have ident : ((a n)⁻¹ • · : Plane → Plane) ∘ (a n • ·) = id :=
    funext fun i => by simp [smul_smul,(pos n).ne']
  rw [← Layout.map_comp,ident,Layout.map_id] at move
  filter_upwards [move,Probe.ceiling b.Z b.track x (half_pos hd)] with u m e
  have r := mul_le_mul_of_nonneg_left m hp.le
  rw [a,mul_add,mul_inv_cancel_left₀ hp.ne',mul_div_cancel₀ _ hp.ne',
    b.base.on_live L _ (faithful b.j nt),b.base.on_live _ _ (faithful b.j nt)] at r
  rw [pay,(b.heat n).on_live _ _ (faithful b.j nt)]
  exact r.trans ((add_le_add_left (e.trans (add_le_of_nonpos_right h)) _).trans_eq
    (by rw [add_assoc,add_halves]; rfl))

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
