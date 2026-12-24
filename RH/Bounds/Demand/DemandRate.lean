module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Lanes.PaperDemand
public import RH.Prices.Places.Family.P13Finite
public import RH.Tensor.Layout.Geometry

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K]

/-- The same family of rows supports all the finitely many multiplications
and restrictions made at a given accuracy. -/
structure Products (G : Filter (Obj K Plane → ℝ)) : Prop where
  res : ∀ {x y : Obj K Plane}, x.Res y → ∀ᶠ p in G, p y ≤ p x
  mul : ∀ {x y : Obj K Plane}, x ≠ 0 → y ≠ 0 → ∀ᶠ p in G, p (x*y) = p x+p y

variable {G : Filter (Obj K Plane → ℝ)} (rows : Products G)
include rows
lemma Products.one : ∀ᶠ p in G, p (1 : Obj K Plane) = 0 := by
  filter_upwards [rows.mul (x:=1) (y:=1) one_ne_zero one_ne_zero] with p e
  rw [one_mul] at e
  linarith

lemma Products.power {x : Obj K Plane} (h : x ≠ 0) (d : ℕ) :
    ∀ᶠ p in G, p (x^d) = (d:ℝ) * p x := by
  induction d with
  | zero => simpa using rows.one
  | succ d ih =>
    filter_upwards [ih, rows.mul (pow_ne_zero d h) h] with p a b
    rw [pow_succ,b,a,Nat.cast_succ,add_mul,one_mul]

end Certified.Watch.Direct
end
