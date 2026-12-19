module
public import RH.Prices.Station.TrialBasic
public import RH.Geometry.Sharing.Lanes.PaperCopy
import RH.Tensor.Wires.Triangle

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width
lemma nats (X : Type) : bits X * log 2 = log (Nat.card X) := by
  rw [bits,Real.logb,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']

/-- The three rules hold on any sufficiently late common row for each
finite list of requests. Prices are in bits. No polygon is an input. -/
structure Reading (G : Filter (Obj K Plane → ℝ)) : Prop extends Direct.Products G where
  wire : ∀ (a b : Plane) (U : Type) [Finite U] [Nonempty U] {δ : ℝ}, 0 < δ →
    ∀ᶠ p in G, |p (Raw.edge K a b U).obj * log 2 - dist a b * log (Nat.card U)| ≤ δ

variable {G : Filter (Obj K Plane → ℝ)} (rows : Reading G)
include rows

lemma Reading.edge (a b : Plane) (U : Type) [Finite U] [Nonempty U] {δ : ℝ}
    (hd : 0 < δ) : ∀ᶠ p in G,
      -δ ≤ p (Raw.edge K a b U).obj * log 2 - dist a b * log (Nat.card U) :=
  (rows.wire a b U hd).mono fun _ h => (abs_le.mp h).1

lemma Reading.triangle (a : Fin 3 → Plane) (X : Type) [Finite X] [Nonempty X]
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ p in G,
    p (Raw.label K a X).obj * log 2 ≤ perim3 (a 0) (a 1) (a 2) * log (Nat.card X) + δ := by
  let c := log (Nat.card X)
  let D := dist (a 0) (a 1) + dist (a 1) (a 2) + dist (a 2) (a 0)
  let B := D * c
  have nb : 0 ≤ B := mul_nonneg (by unfold D; positivity)
    (log_nonneg (by exact_mod_cast (Nat.card_pos (α:=X))))
  obtain ⟨n,h⟩ := exists_nat_gt (3*B/δ+4)
  have hn : 3 ≤ n := by exact_mod_cast
    (show (3:ℝ) ≤ n by linarith only [h,div_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) nb) hd.le])
  have large : 3*B < ((n:ℝ)-4)*δ := (div_lt_iff₀ hd).mp (by linarith only [h])
  let e (i j : Fin 3) := (Raw.edge K (a i) (a j) X).obj
  have one (i j : Fin 3) : ∀ᶠ p in G, p (e i j) * log 2 ≤ dist (a i) (a j) * c + δ/3 :=
    (rows.wire (a i) (a j) X (show 0 < δ/3 by positivity)).mono fun _ v =>
      sub_le_iff_le_add'.mp (abs_le.mp v).2
  filter_upwards [TriangleLayer.cost (G:=G) rows.res rows.mul rows.toProducts.power a X hn,
    one 0 1,one 1 2,one 2 0] with p h c₀ c₁ c₂
  have sum : (p (e 0 1)+p (e 1 2)+p (e 2 0))*log 2 ≤ B + δ := by
    unfold B D
    linarith only [c₀,c₁,c₂]
  change p (Raw.label K a X).obj * log 2 ≤ D / 2 * c + δ
  rw [show D / 2 * c = B / 2 by unfold B;ring]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n-3 by
    linarith only [show (3:ℝ) ≤ n by exact_mod_cast hn])
  unfold e at sum
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ log 2 by positivity),
    mul_le_mul_of_nonneg_left sum (show 0 ≤ (n:ℝ)+1 by positivity),large,nb]
end Width

end Certified.Watch
end
