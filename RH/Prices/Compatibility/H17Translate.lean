-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Demand.RatedScale

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cost of sending the indices to a common site is unchanged by
translation. Interpolate towards a distant translate to make the
contribution of this uniform upper bound arbitrarily small. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice WireGeometry Cube
open Filter
open scoped Classical
namespace Certified.Watch
open Kit Kit.LocalSheet
variable {K : Type} [Field K] (Z : Kit K)

theorem shift_le (x : Obj K Plane) (z : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in paper Z, p (Obj.map (· + z) x) ≤ p x + δ := by
  obtain ⟨A, _, _, f, y, rfl⟩ := Geodesic.finite_source x
  let _ := Fintype.ofFinite A
  let B : ℝ := (∑ i, dist (f i) 0) * coinBits y
  have hB : 0 ≤ B := by unfold B; positivity
  let t := (δ/2)/(B+δ)
  have ht : 0 < t := div_pos (half_pos hd) (add_pos_of_nonneg_of_pos hB hd)
  have small : t ≤ 1 :=
    (div_le_one (add_pos_of_nonneg_of_pos hB hd)).mpr (by linarith only [hd,hB])
  have fee : t * B ≤ δ/2 := (mul_le_mul_of_nonneg_left
      (show B ≤ B+δ from le_add_of_nonneg_right hd.le) ht.le).trans_eq
    (div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos hB hd).ne')
  let u := t⁻¹ • z
  let g := fun i => f i + u
  have eq : (1-t) • f + t • g = (· + z) ∘ f := by
    funext i
    simp only [g,u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_add,sub_smul,one_smul,
      smul_inv_smul₀ ht.ne',Function.comp_apply]
    rw [← add_assoc,sub_add_cancel]
  filter_upwards [paper_interpolate Z y f g (sub_nonneg.mpr small) ht.le (by ring)
      (half_pos hd),paper_star_cost Z y g u,paper_nn Z] with p mid cap pos
  rw [eq] at mid
  rw [Obj.map_map]
  have bound : p (Obj.map g y) ≤ B := by
    simpa only [B,g,dist_eq_norm,add_sub_cancel_right,sub_zero] using cap
  linarith only [mid,fee,mul_le_mul_of_nonneg_left bound ht.le,
    mul_nonneg ht.le (pos (Obj.map f y))]

theorem shift_close (x : Obj K Plane) (z : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in paper Z, |p (Obj.map (· + z) x)*Real.log 2 - p x*Real.log 2| ≤ δ := by
  filter_upwards [shift_le Z x z hd,shift_le Z (Obj.map (· + z) x) (-z) hd] with p a b
  rw [Obj.map_map,show ((· + -z) ∘ (· + z) : Plane → Plane)=id by ext; simp,Obj.map_id] at b
  have hb : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hz : 0 ≤ Real.log 2 := by positivity
  have hδ := mul_le_mul_of_nonneg_left hb hd.le
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right b hz,hδ],
    by linarith only [mul_le_mul_of_nonneg_right a hz,hδ]⟩

end Certified.Watch
end
