import RH.Geometry.Reflection.Geometry.CapacityCone
import RH.Geometry.Reflection.Pages.Cross
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror
open OAI.LinearAlgebra.SpectralBooks AffineMap Set
open scoped RealInnerProductSpace Classical
noncomputable section

namespace FiniteMirror

def ax (x : ℝ) : Plane := !₂[x,0]

lemma ax_on (a b : ℝ) (x : Plane) (hx : x 0 ∈ Icc a b) (hz : x 1 = 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, lineMap (ax a) (ax b) t = x := by
  rw [← segment_eq_Icc (hx.1.trans hx.2), segment_eq_image_lineMap] at hx
  obtain ⟨t,ht,h⟩ := hx
  refine ⟨t,ht,?_⟩
  rw [lineMap_apply_module] at h ⊢
  ext i
  fin_cases i
  · simpa [ax] using h
  · simp [ax,hz]

end FiniteMirror
