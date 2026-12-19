module
public import RH.Prices.Fit.FitFace
public import RH.Tensor.Edges.Realize
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

open WireGeometry Topology

variable {T : Type}

namespace Sheet
variable {G : Filter Ω} {p : Ω → Obj K S → ℝ} (h : Sheet G p)
include h

lemma pull (f : T → S) : Sheet G (fun u x => p u (Obj.map f x)) where
  zero := by simpa only [map_zero] using h.zero
  nonneg _ := h.nonneg _
  mul {x y} hx hy := by
    simp only [map_mul]
    exact h.mul (by simpa using hx) (by simpa using hy)
  tx {x m} hx c := by
    have k := Cert.relabel f c
    rw [Menu.map_single] at k
    filter_upwards [h.tx (by simpa using hx) k] with _ z
    obtain ⟨_,⟨y,hy,rfl⟩,g⟩ := z
    exact ⟨_,hy,g⟩

lemma scale (c : ℝ) (hc : 0 ≤ c) : Sheet G (fun u x => c*p u x) where
  zero := h.zero.mono (by intro _ e; rw [e,mul_zero])
  nonneg x := (h.nonneg x).mono fun _ e => mul_nonneg hc e
  mul hx hy := (h.mul hx hy).mono (by intro _ e; rw [e,mul_add])
  tx hx k := by
    filter_upwards [h.tx hx k] with _ z
    obtain ⟨y,hy,g⟩ := z
    exact ⟨_,hy,mul_le_mul_of_nonneg_left g hc⟩

end Sheet
end ShortFit
end
