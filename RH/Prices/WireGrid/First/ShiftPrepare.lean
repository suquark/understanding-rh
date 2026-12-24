module
public import RH.Prices.WireGrid.First.ShiftPanel
public import RH.Prices.WireGrid.First.FlowFees
import Mathlib.Tactic.Linarith

/-! The old finite denial gives a total distance threshold and a tolerance.
Choose the shift table afterwards. Its letters need no auxiliary upper
bounds on the short wires, which follow from the rotated lists. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open WireTicket Flow

set_option maxHeartbeats 800000 in
theorem prepare (Q : Finset (Obj K Plane × ℚ)) (S : Finset Plane)
    (live : ∀ z ∈ realFees Q, z.1 ≠ 0)
    (bad : ¬ Compatible (basic (allowedKit K)) (realFees Q)) :
    ∃ d : Sites (1 : Obj K Plane), S ⊆ d.P ∧
      (∀ z ∈ Q, z.1.supp ⊆ d.P) ∧
      ∃ (b : Test K d.SlotOf) (θ γ : ℚ), 0 < θ ∧ (γ:ℝ) < Flow.length d.X ∧
        Cert (lhs b.list) (rhs b.list) ∧
        ∀ {J : Type} {t : ℕ} (R : Chart d.SlotOf J t), R.γ = γ →
          (∀ e, (R.upper e:ℝ) ≤ dist (d.X e.1) (d.X e.2) + θ) →
          R.Refuses b (shifted d.index Q) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : Plane)
  let F := insert x (S ∪ Q.biUnion fun y => y.1.finite_supp.toFinset)
  obtain ⟨d,cov,b,η,hη,prev,deny⟩ := blocked _ live (not_frequently.mp bad) F
  have keep : S ⊆ d.P := fun y hy => cov (mem_insert_of_mem (mem_union_left _ hy))
  have supp (z) (hz : z ∈ Q) : z.1.supp ⊆ d.P := by
    intro i hi
    exact cov (mem_insert_of_mem (mem_union_right _
      (mem_biUnion.mpr ⟨z,hz,by simpa using hi⟩)))
  have diff : d.X (d.index x) ≠ d.X (d.index 0) := by
    rw [d.site (cov (mem_insert_self ..)),d.site d.hub]
    exact hx
  obtain ⟨γ,q,θ,_,gap,geo,ht,size,err⟩ := thresholds (length_pos _ _ diff) hη
  refine ⟨d,keep,supp,b,θ,γ,ht,(Rat.cast_lt.mpr gap).trans geo,prev,?_⟩
  intro J t R selected top p ok columns hwire high
  apply deny p ok
  · apply recover (fun i j => p (Flow.wire K i j)) ht size err
    · rw [Flow.pairs,sum_map_toList]
      rw [selected] at high
      exact (sub_le_self _ (Rat.cast_nonneg.mpr ht.le)).trans high
    intro i j
    have upper := (hwire (i,j)).trans (top (i,j))
    exact upper.trans (add_le_add le_rfl (by linarith only [show 0 < (θ:ℝ) from Rat.cast_pos.mpr ht]))
  intro y hy nz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have inc : (Obj.map d.index v.1,v.2) ∈ shifted d.index Q :=
    mem_image_of_mem (fun w => (Obj.map d.index w.1,w.2)) hv
  exact (columns _ inc nz).trans (le_add_of_nonneg_right hη.le)

end FiniteStock.Shifts
end
