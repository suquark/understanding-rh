module
public import RH.Geometry.Integration.Angle
@[expose] public noncomputable section
open Real Set
open scoped Classical
namespace ArcCost

theorem circle.reverse {f : ℝ → ℝ} {m : ℝ} (u : circle f m) :
    circle (fun θ => f (2*π-θ)) m := by
  obtain ⟨P,E,j,d,rfl'⟩ := u
  let g (x : ℝ) := 2*π-x
  refine ⟨fun x => -P (g x), E.image g, ?_,?_,?_⟩
  · exact (j.comp (by unfold g;fun_prop : ContinuousOn g _) fun x hx =>
      ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩).neg
  · intro x hx n
    have i : g x ∈ Ioo (0:ℝ) (2*π) := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    have h := d (g x) i (fun y => n (Finset.mem_image.mpr ⟨_,y,sub_sub_cancel ..⟩))
    simpa [Function.comp_def,g] using! (h.scomp x ((hasDerivAt_id' x).const_sub (2*π))).neg
  · simp only [g,sub_self,sub_zero,neg_sub_neg]
    exact rfl'
end ArcCost
