module
public import RH.Prices.Places.Slopes.OffsetRange
import all RH.Prices.Places.Slopes.OffsetRange
public import RH.Prices.Places.Sensors.SectorPage
import all RH.Prices.Places.Sensors.SectorPage
public import RH.Bounds.PrimePowers.Gain.Global
import all RH.Bounds.PrimePowers.Gain.Global
import all RH.Bounds.PrimePowers.Gain.Variation
import all RH.Bounds.PrimePowers.Gain.Slices

noncomputable section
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

open Gain Primes Run
variable {T : Sensors (𝓞 ℚ) L}
    {peak U h R τ : ℝ} {d u : T.I → ℝ} {allowed : Nat.Primes → Prop}
    (f : Geometry T allowed d peak (h + R + τ))

set_option maxHeartbeats 1400000 in
private theorem one_block
    (old : Shared Z i V S U)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hs : 0 < τ) (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (fee0 : 0 ≤ U + 4 * ∑ j, exp (-R) / d j)
    (k : ℕ) (q : ℚ)
    (big : need peak (h+R+τ) τ f.keys.card (∑ j, peak/d j) f.radius (τ * slice k) ≤ q)
    (tag : ∀ v : FinPlace ℚ, v.resPrime ∈ f.keys →
      Tagged V S v T.z (f.requests v.resPrime) (allowance k (steps q))) :
    ∀ᶠ z : ℝ in atTop, Costs (plus Z) (point i V (S ++ T) z) (point i V S z)
      ((peak * (U + 4 * ∑ j, exp (-R) / d j) + τ * slice k) / τ) := by
  let M : ℝ := f.keys.card
  let G := h + R + τ
  let t := stride peak M τ q
  let fee := U + 4 * ∑ j, exp (-R) / d j
  let η := τ * (slice k:ℝ) / 2 / peak
  let δ := allowance k (steps q) / 2
  have h0 := f.inside 0 (by rw [norm_zero]; exact mul_nonneg (by norm_num) f.positive.le)
  have eps : 0 < τ*(slice k:ℝ) := mul_pos hs (slice_pos _)
  have start {z : ℝ} (hz : 0 < z) :
      Costs (plus Z) (point i V (S ++ T) z) (point i V (page S f t M 0) z) 0 := by
    have zer : shift t G M (0 : f.keys → ℕ) = 0 := by
      funext p
      simp [shift,age_zero]
    change Costs _ _ (point i V (S ++ layer f (depth t τ M 0) (shift t G M 0)) z) _
    rw [zer,depth,age_zero,Nat.cast_zero,zero_mul,layer,Sensors.lower_zero]
    refine append_mono Z i V S hz ?_
    intro j
    let T' := {T with tent := f.tent 0}
    refine .inr ⟨_, T'.has j, fun x => ?_⟩
    rcases le_or_gt ((T.tent j).W x) 0 with h' | h'
    · exact le_max_of_le_right h'
    · exact le_max_of_le_left (f.anchor h0 j x h')
  have hcap : 0 ≤ ∑ j, peak/d j := Finset.sum_nonneg fun j _ =>
    div_nonneg hp.le (f.cut h0 j).1.le
  rcases isEmpty_or_nonempty f.keys with hE|hN
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    have tail : Costs (plus Z) (point i V (page S f t M 0) z) (point i V S z) 0 := by
      refine append_le Z i V S hz ?_
      intro j x
      have zer : shift t G M (0 : f.keys → ℕ) = 0 := Subsingleton.elim _ _
      change ((f.tent (shift t G M 0) j).lower (depth t τ M 0)).W x ≤ 0
      rw [zer,depth,age_zero,Nat.cast_zero,zero_mul,Tent.lower_zero,
        ← f.shift h0 h0 hp.le (fun p => isEmptyElim p) j x, Tent.W_lower, max_eq_left hp.le]
      exact sub_nonpos.mpr (f.bound h0 j x)
    refine ((start hz).trans tail).mono ?_
    rw [add_zero]
    exact div_nonneg (add_nonneg (mul_nonneg hp.le fee0) eps.le) hs.le
  have mass : 0 < M := by
    have e : ∑ _p : f.keys, (1 : ℝ) = M := by simp [M]
    rw [←e]
    exact Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty
  have hg : 0 < G := add_pos_of_nonneg_of_pos (add_nonneg hh hR) hs
  have ht : 0 < t := stride_pos hp mass hs q
  have he : 0 < η := div_pos (half_pos eps) hp
  have pos := (allocation hp hs mass k q).1
  have ep : 0 < (δ:ℝ) := Rat.cast_pos.mpr (half_pos pos)
  let I := { b : f.keys → ℕ // Base f.region t G M (steps q) b }
  let : Finite I := finite_base f.region t G M (steps q)
  have edgeAt (b : I) :=
    page_edge Z i V S f old hh hR hs mass ht he hw pos tag b.val b.prop
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_all.mpr edgeAt,
    cool_eventually t 1 ep] with z hz edges cool
  rw [mul_one] at cool
  refine ((start hz).trans (reach Z i V f.keys (point i V S z)
    (fun b => point i V (page S f t M b) z) f.positive f.inside hp hcap rfl
    mass hg hs fee0 k q big hz cool ?_ ?_ ?_)).mono (zero_add _).le
  · intro b last hx
    have eq : depth t τ M b = peak := by
      have hn : (0:ℝ) < steps q := by exact_mod_cast (Nat.succ_pos _ : 0 < steps q)
      rw [depth,last]
      unfold t stride
      field_simp
    refine append_le Z i V S hz ?_
    intro j x
    change ((f.tent (shift t G M b) j).lower (depth t τ M b)).W x ≤ 0
    rw [Tent.W_lower,eq,max_eq_left hp.le]
    exact sub_nonpos.mpr (f.bound hx j x)
  · intro b _ hx
    refine peak_cost Z i V S (layer f (depth t τ M b) (shift t G M b)) hp.le d
      (fun j => lowered_cut (f.cut hx j)) ?_ z hz
    intro j x
    change ((f.tent (shift t G M b) j).lower (depth t τ M b)).W x ≤ peak
    rw [Tent.W_lower]
    exact (sub_le_self _ (le_max_right ..)).trans (f.bound hx j x)
  · exact fun b hb => edges ⟨b,hb⟩

/-- Only the local paths and the row gains are used. Neither a bound
on every sensor layout nor the existence of a global price is needed. -/
public theorem schedule
    {r : ℝ}
    (old : Shared Z i V S U)
    (hU : 0 ≤ U) (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (table : ∀ j, Gain.Table (d j) (u j))
    (D : Finset Nat.Primes) (gain : ∀ j, Gain.Certified (fun p => p ∈ D) (h + r) (table j))
    {book : High.History.Book}
    (fit : ∀ j, ExactPrice.Offset.SlopeStep.calibrated book (T.tent j) (d j) (u j) peak (table j).δ) :
    ∀ {A H N M : ℕ}, 0 < A → D.card ≤ M → h ≤ (H:ℝ) → 2 ≤ r → peak ≤ (ExactPrice.Offset.SlopeStep.cap book:ℝ) →
    (∀ j, (table j).N = N) →
    (∀ j, (ExactPrice.Offset.SlopeStep.cut book:ℝ) ≤ d j) →
    (∀ j, (ExactPrice.Offset.SlopeStep.drift book A N:ℝ) ≤ d j ∧
      (ExactPrice.Offset.SlopeStep.drift book A N:ℝ) ≤ (u j-d j) / (N+1:ℝ)) →
    ∀ k : ℕ, let q := ExactPrice.Offset.SlopeStep.ask book A N H M (Fintype.card T.I) k
      (∀ v : FinPlace ℚ, v.resPrime ∈ D →
        Tagged V S v T.z (fun j => (table j).ticket (T.tent j) v.resPrime)
          (allowance k (steps q))) →
      ∀ᶠ z : ℝ in atTop, Costs (plus Z) (point i V (S ++ T) z) (point i V S z)
        ((peak * (U + 4 * exp (-(r / 2)) * ∑ j, 1 / d j) + (r / 2) * slice k) / (r / 2)) := by
  let R := r / 2
  have hR : 0 ≤ R := (half_pos hr).le
  have fee0 : 0 ≤ U + 4 * ∑ j, Real.exp (-R) / d j :=
    add_nonneg hU (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      div_nonneg (Real.exp_pos _).le (window j).pos.le))
  have hgoal : h + R + R = h + r := by rw [add_assoc,add_halves]
  have usable : ∀ j, Gain.Certified (fun p => p ∈ D) (h + R + R) (table j) := by
    rw [hgoal]
    exact gain
  let f := modelOn hp
    (show 0 < h + R + R by rw [hgoal]; exact add_pos_of_nonneg_of_pos hh hr)
    window table D (fun j => (usable j).1) (fun j => (usable j).2) (allowed := (fun p => p ∈ D)) (fun _ hp => hp)
  rw [mul_assoc (4 : ℝ), Finset.mul_sum]
  simp_rw [mul_one_div]
  intro A H N M ha hM hH hτ hP level lower gaps blockNo
  have radius := ExactPrice.Offset.SlopeStep.model_radius D hp
    (show 0 < h + R + R by rw [hgoal]; exact add_pos_of_nonneg_of_pos hh hr)
    window table usable fit level gaps
  let q := ExactPrice.Offset.SlopeStep.ask book A N H M (Fintype.card T.I) blockNo
  exact one_block Z i V S f old hh hR (half_pos hr) hp hw fee0 blockNo q
    (ExactPrice.Offset.SlopeStep.ask_ok d ha hM hp.le hP hh hH
      (show 1 ≤ R by unfold R; linarith only [hτ]) lower radius)

end Certified.RationalRead.LocalBound.FiniteDemand
end
