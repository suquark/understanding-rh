module
public import RH.Bounds.Upper.ChillBase
import Mathlib.Tactic.Positivity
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

namespace Sheet
variable (b : Sheet K p)

open Replay.Thin

lemma height (n : ℕ) (L : Layout Plane X) (nt : T ≠ 0) {c : ℝ}
    (bound : ∀ i, b.v.val.abv (b.j (T i)) ≤ exp c) (hd : 0 < δ) :
    ∀ᶠ u in Probe.series b.Z, b.pay n L T u ≤ area L + δ + (2:ℝ)^n * c := by
  let r := b.heat n
  have sc (i : X) : Heat.av b.v.val.isNonarchimedean
      (show (0:ℝ) < 2^n by positivity) ((b.j ∘ T) i) ≤ exp ((2:ℝ)^n * c) := by
    by_cases h : (b.j ∘ T) i = 0
    · rw [h,map_zero]; exact exp_pos _ |>.le
    apply (Real.log_le_iff_le_exp (AbsoluteValue.pos _ h)).mp
    rw [Heat.log_av]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_iff_le_exp (b.v.val.abv.pos h)).mpr (bound i)) (by positivity)
  have close (i : Plane) (hi : i ∈ L.supp) :
      dist (id i) ((0 : Plane → Plane) i) ≤ sumDist L.finite_supp.toFinset :=
    Finset.single_le_sum (f:=fun x => dist x (0:Plane)) (fun _ _ => dist_nonneg)
      (L.finite_supp.mem_toFinset.mpr hi)
  filter_upwards [r.collapsed_bound L (b.j ∘ T) (faithful b.j nt) sc,
    r.move_le L _ (faithful b.j nt) id 0 close hd] with u h a
  rw [Layout.map_id] at a
  exact sub_le_iff_le_add.mp (abs_le.mp a).2 |>.trans (add_le_add le_rfl h)

lemma drop (n : ℕ) (L : Layout Plane X) (nt : T ≠ 0) (red : b.ρ ∘ T = 0)
    (enough : area L < (2:ℝ)^n * log p) :
    ∀ᶠ u in Probe.series b.Z, b.pay n L T u ≤ 0 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [b.height n L nt (c:=-log p) (fun i => by
    rw [exp_neg,exp_log hp]
    exact gap b.j b.ρ b.v b.prime (r:=T i) (congrFun red i)) (sub_pos.mpr enough)] with u h
  rw [add_sub_cancel,mul_neg,add_neg_cancel] at h
  exact h


end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
