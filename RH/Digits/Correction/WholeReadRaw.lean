import RH.Digits.Tables.WeightViewRaw
import RH.Digits.Correction.WeightBinaryReadTerms

/-! Reading the integer correction requires only the chosen pair records,
the permutation and the auxiliary labels on the original assignment set. -/
namespace UniformDigits.Whole
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open BinaryCompute (Params Rank Seed)
open BinaryRead Filter Weight.Read
open Weight.Table (Raw rawTerms rawMore geo)
open scoped Classical
noncomputable section

variable {Ω : Type*} {μ : Filter Ω} (v : Params) (n : ℕ)

open BinaryChoice (cell fork)

set_option maxHeartbeats 420000 in
private theorem raw_aux (J : Ice μ (ZMod 2)) :
    Aux J (rawTerms v n) (rawMore v n) := by
  intro b i l
  let W := rawMore v n
  let z := fun k (a : Raw v n) => a.1.mask k l
  have localRead (k : Rank v) : Available J W (cell v ∅ k) (z k) :=
    Available.of_holds J (((BinaryView.mask v n k).map (fun d => d l)).pull_center
      (f := Prod.fst) (fun _ _ _ h => h.1.1.1))
  have totals : W.center.Holds (speed v) (fun a => a.1.2.1 l) :=
    ((BinaryFanPaid.total_speed v n).map (fun d => d l)).pull_center
      (f := Prod.fst) (fun _ _ _ h => h.1.1)
  have sum : Available J W (Cell.seg (speed v)) (fun a => ∑ k, z k a) := by
    refine (Available.atPoint J totals).congr ?_
    intro a
    have e := congrFun a.1.mask_sum l
    simp only [Finset.sum_apply] at e
    exact e.symm
  exact (Available.by_order (T:=cell v ∅) (J:=J) (V:=W) (a:=speed v) (z:=z)
    (R:=fun j : Rank v => Cell.hull (BinaryChoice.carry v j.val))
    localRead sum (BinaryChoice.inherited v) (fork v) (Seed.firstRank v b i)).map
    (fun d => (d.val : ℤ))



private theorem raw_perm :
    (rawMore v n).center.Holds axis (rawTerms v n).π := by
  let t := 3 * BinaryCompute.controllerHeight v
  have ht : 1 ≤ t := by
    unfold t
    have hb : 1 ≤ (v.B:ℝ) := v.layout.layout.B_one
    linarith only [one_le_pow₀ (n:=6000) hb, BinaryCompute.height_le v]
  have hp : (rawMore v n).center.Holds !₂[t,0] (rawTerms v n).π := by
    refine .actual fun a z h => ?_
    exact (BinaryView.origin_le v n h.1.1.1).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have ht' := zero_lt_one.trans_le ht
  have hs := hp.segment ((rawMore v n).holds_zero (rawTerms v n).π)
    (inv_pos.mpr ht').le (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) (by ring)
  have eq : t⁻¹ • !₂[t,0] + (1-t⁻¹) • (0:Plane) = axis := by
    rw [smul_zero, add_zero]
    ext i
    fin_cases i <;> simp [axis, ht'.ne']
  rwa [eq] at hs

/-- The label segment is determined by the row layout. No translated
interval or prime is chosen for this read. -/
theorem read_raw (J : Ice μ (ZMod 2)) (l : Fin n) :
    Available J (rawMore v n) (Cell.seg axis) ((rawTerms v n).E l) := by
  exact terms (W := rawMore v n) J (rawTerms v n)
    (fun b i _ => geo v b i)
    (fun b i k _ _ _ h => h.2 b i k) (raw_perm v n) (raw_aux v n J) l

end
end UniformDigits.Whole
