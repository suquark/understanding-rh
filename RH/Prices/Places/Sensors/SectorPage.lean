module
public import RH.Bounds.PrimePowers.Sector.SectorEdge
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

private def layer (y : ℝ) (x : f.keys → ℝ) : Sensors (𝓞 ℚ) L :=
  ({ T with tent := f.tent x } : Sensors (𝓞 ℚ) L).lower (fun _ => y)

private def page (t M : ℝ) (b : f.keys → ℕ) :=
  S ++ layer f (depth t τ M b) (shift t (h+R+τ) M b)

set_option maxHeartbeats 1100000 in
private theorem page_edge {M t η : ℝ}
    (old : Shared Z i V S U)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hs : 0 < τ)
    (hM : 0 < M) (ht : 0 < t) (he : 0 < η)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    {a : ℚ} (ha : 0 < a)
    (tag : ∀ v : FinPlace ℚ, v.resPrime ∈ f.keys →
      Tagged V S v T.z (f.requests v.resPrime) a)
    {N : ℕ} (b : f.keys → ℕ) (hb : Base f.region t (h+R+τ) M N b) :
    let δ := a / 2
    let fee := U + 4 * ∑ j, exp (-R) / d j
    ∀ᶠ z : ℝ in atTop, ∃ A : Floor L,
      t/z * weight V A.family A.W ≤ t*(η/4) ∧
      Costs (plus Z) (point i V (page S f t M b) z)
        (damped i V A.family A.h A.R A.W (t/M) z) (t/M * fee + δ) ∧
      nextSectors Z i V A.family f.keys t z (4*δ)
        (fun p => page S f t M (touch b p)) := by
  let G := h+R+τ
  let x := shift t G M b
  let w := up t G M b
  let y := depth t τ M b
  let y' := y + t*(τ/M)
  have hy : 0 ≤ y := by unfold y depth; positivity
  have hy' : 0 ≤ y' := add_nonneg hy (mul_pos ht (div_pos hs hM)).le
  have hG : 0 < G := add_pos_of_nonneg_of_pos (add_nonneg hh hR) hs
  have hx : x ∈ f.region := hb.2.1
  have hw' : w ∈ f.region := hb.2.2.1
  let child (p : f.keys) := layer f y' (shift t G M (touch b p))
  have left : (fun p => page S f t M (touch b p)) = (fun p => S ++ child p) := by
    funext p
    have eq : depth t τ M (touch b p) = y' := by
      simp only [y',y,depth,next,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [page,eq]
  rw [left]
  have cut (j : T.I) : ((layer f y' w).tent j).ValidCut (d j) :=
    lowered_cut (f.cut hw' j)
  refine edge Z i V S old hh hR hM ht he (layer f y' w)
    (page S f t M b)
    hw d cut f.requests (fun p => (child p).tent) ha tag ?_ ?_
  · intro p j
    have mv : shift t G M (touch b p) =
        w - t • (fun q : f.keys => if q = p then G else 0) :=
      by
        funext q
        change shift t G M (touch b p) q = up t G M b q - t * (if q = p then G else 0)
        rw [shift_touch,mul_ite,mul_zero]
    exact (f.cover hw' (hb.2.2.2 p) p.val p.prop t ht mv j).lower hy'
  · intro z hz
    refine append_mono Z i V S hz ?_
    intro j
    refine .inr ⟨_, ((layer f y' w).lower (fun _ => t/M*(h+R))).has j, fun z => ?_⟩
    apply le_max_of_le_left
    change ((f.tent x j).lower y).W z ≤ (((f.tent w j).lower y').lower (t/M*(h+R))).W z
    have ht' : 0 ≤ t*(G/M) := (mul_pos ht (div_pos hG hM)).le
    have eq := f.shift hw' hx ht' (fun k => by simp [x,w,up]) j z
    rw [Tent.W_lower,max_eq_left ht'] at eq
    rw [Tent.W_lower,Tent.W_lower,Tent.W_lower,max_eq_left hy,max_eq_left hy',
      max_eq_left (show 0 ≤ t/M*(h+R) from by positivity)]
    have same : (f.tent w j).W z - t * (G / M) = (f.tent x j).W z := eq
    rw [←same]
    exact le_of_eq (by unfold y' G; ring)

end Certified.RationalRead.LocalBound.FiniteDemand
end
