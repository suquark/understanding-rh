module
public import RH.Bounds.PrimePowers.Sector.SectorDirect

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

open Gain Primes Run

set_option maxHeartbeats 950000 in
/-- Every prime works with the original parent. Only the charges below
depend on the auxiliary bound W. -/
theorem edge
    {U h R M t η : ℝ} (old : Shared Z i V S U)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hM : 0 < M) (ht : 0 < t) (he : 0 < η)
    (T parent : Sensors (𝓞 ℚ) L)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (d : T.I → ℝ) (cut : ∀ j, (T.tent j).ValidCut (d j))
    (B : Nat.Primes → T.I → TagRequest) (Y : s → T.I → Tent)
    {a : ℚ} (ha : 0 < a)
    (tag : ∀ v : FinPlace ℚ, v.resPrime ∈ s → Tagged V S v T.z (B v.resPrime) a)
    (covered : ∀ p : s, ∀ j, Covered p.val t (T.tent j) (Y p j) (B p.val j))
    (pre : ∀ z > 0, Costs (plus Z) (point i V parent z)
        (point i V (S ++ T.lower (fun _ => t/M * (h + R))) z) 0) :
    let δ := a / 2
    let fee := U + 4 * ∑ j, exp (-R) / d j
    ∀ᶠ z : ℝ in atTop, ∃ A : Floor L,
      t/z * weight V A.family A.W ≤ t*(η/4) ∧
      Costs (plus Z) (point i V parent z) (damped i V A.family A.h A.R A.W (t/M) z)
        (t/M * fee + δ) ∧
      nextSectors Z i V A.family s t z (4*δ)
        (fun p => S ++ {T with tent := Y p}) := by
  intro δ fee
  obtain ⟨H,B',W,hb,hz,hr,high,restoreA⟩ := attach Z i V S T old hh hR hw d cut
  let A : Floor L := ⟨S ++ T,H,B',W,hb,hz,hr,high⟩
  have one (p : s) := direct_hot Z i V s p ht ha S T (B p.val) (Y p) d
    (fun v hv => by rw [← hv]; exact tag v (hv.symm ▸ p.prop)) cut (covered p)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr one,
    cool_eventually t (weight V A.family A.W)
      (show 0 < t*(η/4) by positivity)] with z hz arrowsA cool
  refine ⟨A,cool,?_,?_⟩
  · have nonneg : 0 ≤ ∑ j, exp (-R) / d j :=
      Finset.sum_nonneg fun j _ => div_nonneg (exp_pos _).le (cut j).1.le
    refine ((pre z hz).trans (restoreA (div_pos ht hM) hz)).mono ?_
    have ep : 0 ≤ (δ:ℝ) := by unfold δ; positivity
    unfold fee
    linarith only [ep,mul_nonneg (div_pos ht hM).le nonneg]
  · exact fun p => (arrowsA p).mono (by
      unfold δ
      rw [Rat.cast_div,Rat.cast_ofNat]
      exact le_of_eq (by ring))

end Certified.RationalRead.LocalBound.FiniteDemand
end
