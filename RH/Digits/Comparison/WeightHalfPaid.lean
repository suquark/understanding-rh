import RH.Digits.Holdings.WeightHalfView
import RH.Digits.Comparison.WeightTablePrice
import RH.Digits.Splitting.BinaryPaidStep

/-! The extra α cut starts at the origin with the same bound as the β cut. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Half
open BinaryInitial BinaryChoice BinaryPaid
open Budget (Tfinal Tfinal_pos N N_pos)
variable {Ω : Type*} {F : Filter Ω} {k I : Type} [Field k]
  {p : Ω → Obj k Plane → ℝ} {J : Ice F (ZMod 2)} {V : View Plane I}

theorem paid (v : Program.Params) (G : Geometry (layout v))
    (hG : G.out 1 = (Table.outLength v 1 : ℝ)) (w : I → OneCompute.Input)
    (rows : Direct.Table (F.map p))
    (bound : ∀ i, |Program.value v (w i) 1| ≤ (Tfinal v 1 : ℤ)) :
    Extends p J V (splitView ∅ (G.down 1 (lo G.fan)) (G.up 1 (lo G.fan))
      (fun i => Program.value v (w i) 1) (2 * Tfinal v 1 * N v 1))
      (1 / (v.Qrow : ℝ) / 4) := by
  have hT := Tfinal_pos v 1
  have hN := N_pos v 1
  have hm : 0 < 2 * Tfinal v 1 * N v 1 := Nat.mul_pos (Nat.mul_pos (by decide) hT) hN
  have ht : Tfinal v 1 ≤ 3 * Tfinal v 1 * N v 1 :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_right _ hN)
  intro U _ _ n π U₁ U₂ b z f e h₁ state
  refine BinaryPaid.split (J := J) (V := V) rows
    ∅ (G.down 1 (lo G.fan)) (G.up 1 (lo G.fan)) _ hm (at_origin _) bound ?_ π h₁ state
  rw [Geometry.down, Geometry.up, hG]
  exact Table.out_pay v 1 _ (Order.move_ne G.forward (normal_ne (lo G.fan))) hT ht

end UniformDigits.Weight.Half
end
