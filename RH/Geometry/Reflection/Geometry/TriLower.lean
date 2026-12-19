import RH.Geometry.Reflection.Lanes.PairTest
import RH.Geometry.Reflection.Twist.TwistSpec
import RH.Geometry.Reflection.Geometry.DirectFit
import RH.Tensor.Wires.Restriction
import RH.Tensor.Cost.Labels
import RH.Geometry.Reflection.Geometry.TriPlaneCut

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror
open scoped Classical
open Set Filter Topology
noncomputable section

namespace FiniteMirror
variable {T w : ℝ} {B S : Finset Plane}

def Contacts (S : Finset Plane) : Prop := 0 ∈ S ∧ ax (-1/2) ∈ S

lemma extend (h : MirrorData T w B S) :
    ∃ U : Finset Plane, (↑U : Set Plane) ⊆ convexHull ℝ (↑S : Set Plane) ∧
      MirrorData T w B (S ∪ U) ∧ Contacts (S ∪ U) := by
  obtain ⟨a,b,ha,hb,ha',hb'⟩ := h.axis
  have lo : a ≤ -1 := by linarith [h.one_le]
  have hi : 1 ≤ b := h.one_le.trans hb
  let U : Finset Plane := {0,ax (-1/2)}
  have inner (s : ℝ) (hs : s ∈ Icc a b) : ax s ∈ convexHull ℝ (↑S : Set Plane) := by
    obtain ⟨t,ht,hz⟩ := FiniteMirror.ax_on a b (ax s) hs (by simp [ax])
    rw [← hz]
    exact (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ _ ha') (subset_convexHull ℝ _ hb') ht
  refine ⟨U,?_,{ h with lower := ?_, axis := ?_ },
    by simp [U],by simp [U]⟩
  · intro x hx
    simp [U] at hx
    rcases hx with rfl|rfl
    · have z : ax 0 = 0 := by ext i; fin_cases i <;> simp [ax]
      rw [← z]
      exact inner 0 ⟨by linarith,by linarith⟩
    · exact inner _ ⟨by linarith [h.one_le],by linarith [h.one_le]⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hS|hU
    · exact h.lower _ hS
    simp [U] at hU
    rcases hU with rfl|rfl <;> simp [ax]
  · exact ⟨a,b,ha,hb,Finset.mem_union_left _ ha',Finset.mem_union_left _ hb'⟩

lemma shared (h : MirrorData T w B S) : (0 : Plane) ∈ convexHull ℝ (↑S : Set Plane) := by
  obtain ⟨U,sub,-,ho,-⟩ := extend h
  rcases Finset.mem_union.mp ho with hS | hU
  · exact subset_convexHull ℝ (↑S : Set Plane) hS
  · exact sub hU

end FiniteMirror
end
