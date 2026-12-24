import RH.Digits.Holdings.WeightThreeView
import RH.Digits.Holdings.WeightHolds

/-! The two tips of a cut control the two closed half planes. -/
noncomputable section
namespace UniformDigits.Weight.Table
open BinaryChoice
open OneFan (Point)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View plane_inner)
open scoped Classical RealInnerProductSpace

variable {D : OneBox.Layout} (G : Geometry D) {a : ℕ} (ha : a ≤ 1) (z : ℝ)

include ha in
theorem strong_down (p : Point) (hp : p.2 ≤ z * p.1) :
    OneFan.strength D a * ‖vec (Order.turn G.forward p)‖ ≤ (Cell.hull (∅ ∪ G.down a z)).support (vec (Order.turn G.forward p)) := by
  refine Order.wall G.forward (D.layout.H_pos.trans_le (OneFan.strength_ge D a)).le
    (G.out_ge a ha) (normal_ne z)
    (fun _ hu => Cell.mem_hull (Finset.mem_union_right _ hu)) p ?_
  norm_num [normal, vec, plane_inner]
  linarith only [hp]

include ha in
theorem strong_up (p : Point) (hp : z * p.1 ≤ p.2) :
    OneFan.strength D a * ‖vec (Order.turn G.forward p)‖ ≤ (Cell.hull (∅ ∪ G.up a z)).support (vec (Order.turn G.forward p)) := by
  refine Order.wall G.forward (D.layout.H_pos.trans_le (OneFan.strength_ge D a)).le
    (G.out_ge a ha) (neg_ne_zero.mpr (normal_ne z))
    (by rw [Order.move_neg]; exact fun _ hu => Cell.mem_hull (Finset.mem_union_right _ hu)) p ?_
  norm_num [normal, vec, plane_inner]
  linarith only [hp]

variable {I : Type} {V : View Plane I} {q : ℤ} {H : PositiveRead.Rules Cell I q}

def chord (ha : a ≤ 1) {x : I → ℤ} {u : I → ℕ}
    (ord : division ∅ (G.down a z) (G.up a z) x u ≤ V)
    (support : ∀ U p, H.support U p = U.support (vec p))
    (read : ∀ {U : Cell} {x : I → ℤ}, V.center.HoldsOn U.vertices x → H.read U x) :
    Chord (Order.chart G.forward (plane V H support read)) (OneFan.strength D a) z x (fun i => u i) := by
  obtain ⟨l,r⟩ := BinaryChoice.outputs ord (at_origin _)
  have pos := (D.layout.H_pos.trans_le (OneFan.strength_ge D a)).le
  exact ⟨Cell.hull (∅ ∪ G.down a z),Cell.hull (∅ ∪ G.up a z),l,r,
    Order.outside G.forward support pos (fun p h => strong_down G ha z p (not_lt.mp h)),
    Order.outside G.forward support pos (fun p h => strong_up G ha z p (not_lt.mp h))⟩

end UniformDigits.Weight.Table
end
