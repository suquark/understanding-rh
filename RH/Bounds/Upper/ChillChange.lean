module
public import RH.Bounds.Upper.ChillGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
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

omit [Finite X] in
lemma lifted (ht : b.ρ ∘ T ≠ 0) : T ≠ 0 := by
  intro e; exact ht (by ext; simp [e])

lemma add (n : ℕ) (s : Finset Plane) (hs : s.Nonempty) (sub : L.supp ⊆ s)
    (nt : T ≠ 0) (nu : U ≠ 0) (ns : T+U ≠ 0) (hd : 0 < δ) :
    ∀ᶠ u in Probe.series b.Z, b.pay n L (T+U) u ≤
      max (b.pay n L T u) (b.pay n L U u) + Flat.width s * log 2 + δ := by
  have h : b.j ∘ (T+U) = b.j ∘ T + b.j ∘ U := by ext; simp
  have H := faithful b.j ns
  rw [h] at H
  let r := b.heat n
  filter_upwards [r.exact.sum (.intro s hs L sub _ _ (faithful b.j nt)
    (faithful b.j nu) H) hd] with z he
  rw [pay,pay,pay,h,r.on_live L _ H,r.on_live L _ (faithful b.j nt),
    r.on_live L _ (faithful b.j nu)]
  exact he

lemma power_cost (n k : ℕ) (L : Layout Plane X) (nt : T ≠ 0) :
    ∀ᶠ u in Probe.series b.Z, b.pay n (L.pow k) (tpow T k) u = k * b.pay n L T u := by
  simpa only [pay,map_power,Family.on_id] using (b.heat n).power L (faithful b.j nt) k

lemma compare_at {s : Finset Plane} (hs : s.Nonempty) (sub : L.supp ⊆ s)
    (nu : b.ρ ∘ U ≠ 0) (eq : b.ρ ∘ T = b.ρ ∘ U)
    {k n : ℕ} (hk : 0 < k) (hd : 0 < δ) (fee : Flat.width s * log 2 < k * δ)
    (depth : area (L.pow k) < (2:ℝ)^n * log p) :
    ∀ᶠ u in Probe.series b.Z, b.pay n L T u ≤ b.pay n L U u + δ := by
  have nt : b.ρ ∘ T ≠ 0 := eq ▸ nu
  have uk : b.ρ ∘ tpow U k ≠ 0 := by rw [map_power]; exact powers nu k
  have same : b.ρ ∘ tpow T k = b.ρ ∘ tpow U k := by rw [map_power,map_power,eq]
  have tk : b.ρ ∘ tpow T k ≠ 0 := by rwa [same]
  let B := tpow T k - tpow U k
  have h : ∀ᶠ u in Probe.series b.Z, b.pay n (L.pow k) (tpow T k) u ≤
      b.pay n (L.pow k) (tpow U k) u + k * δ := by
    by_cases nz : B = 0
    · rw [sub_eq_zero.mp nz]
      exact .of_forall fun _ => le_add_of_nonneg_right (by positivity)
    have small : b.ρ ∘ B = 0 := by ext i; simpa [B] using sub_eq_zero.mpr (congrFun same i)
    have id : tpow U k + B = tpow T k := add_sub_cancel _ _
    have h := b.add n s hs ((L.supp_pow k).trans sub) (b.lifted uk) nz (id.symm ▸ b.lifted tk) (sub_pos.mpr fee)
    rw [id] at h
    filter_upwards [h,b.lower n _ uk,b.drop n _ nz small depth] with u hi lo gap
    rw [max_eq_left (gap.trans lo),add_assoc,add_sub_cancel] at hi
    exact hi
  filter_upwards [h,b.power_cost n k L (b.lifted nt),b.power_cost n k L (b.lifted nu)] with u a x y
  rw [x,y,←mul_add] at a
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hk : (0:ℝ)<k)).mp a

lemma change (L : Layout Plane X) (nu : b.ρ ∘ U ≠ 0) (eq : b.ρ ∘ T = b.ρ ∘ U)
    (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z, |b.pay n L T u - b.pay n L U u| ≤ δ := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have sub : L.supp ⊆ s := by simp [s]
  let k := ⌊(Flat.width s * log 2) / δ⌋₊ + 1
  have fee : Flat.width s * log 2 < k * δ := by
    rw [← div_lt_iff₀ hd,Nat.cast_succ]; exact Nat.lt_floor_add_one _
  have hp : 0 < log p := log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop (area (L.pow k) / log p))] with n hn
  have depth := (div_lt_iff₀ hp).mp hn
  filter_upwards [b.compare_at hs sub nu eq (Nat.succ_pos _) hd fee depth,
    b.compare_at hs sub (by rw [eq];exact nu) eq.symm (Nat.succ_pos _) hd fee depth] with u h f
  exact abs_sub_le_iff.mpr ⟨by linarith only [h],by linarith only [f]⟩


end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
