module
public import RH.Prices.Compatibility.H17Plain
public import RH.Bounds.Demand.RatedScale

/-! Translation adds a constant placement. Its price is zero. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice WireGeometry Cube
open Filter
open scoped Classical
namespace Certified.Watch
open Kit Kit.LocalSheet
variable {K : Type} [Field K] (Z : Kit K)

theorem shift_le (x : Obj K Plane) (z : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in paper Z, p (Obj.map (· + z) x) ≤ p x + δ := by
  filter_upwards [paper_linear Z x id (fun _ => z) (a:=1) (b:=1)
      zero_le_one zero_le_one hd, paper_colocate Z x z] with p add co
  rw [one_smul,one_smul,Obj.map_id,co,one_mul,one_mul,add_zero] at add
  exact add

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
