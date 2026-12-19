module
public import RH.Prices.Local.ApproxRay
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open Set
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry.CatLocal.Approx

abbrev V := ℝ × ℝ
def U : Set V := {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1+v.2 ≤ 1}
def mix (s : ℝ) (x y : V) : V := (1-s) • x + s • y

theorem inside {s : ℝ} {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hs : s ∈ Icc (0:ℝ) 1) : mix s x y ∈ U := by
  have p := sub_nonneg.mpr hs.2
  refine ⟨add_nonneg (mul_nonneg p hx.1) (mul_nonneg hs.1 hy.1),
    add_nonneg (mul_nonneg p hx.2.1) (mul_nonneg hs.1 hy.2.1),?_⟩
  change (1-s)*x.1+s*y.1+((1-s)*x.2+s*y.2) ≤ 1
  linarith only [mul_le_mul_of_nonneg_left hx.2.2 p,mul_le_mul_of_nonneg_left hy.2.2 hs.1]

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry.CatLocal.Approx
