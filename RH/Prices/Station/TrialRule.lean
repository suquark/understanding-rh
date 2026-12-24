-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Compatibility.HCarry
public import RH.Geometry.Sharing.Lanes.PaperView
public import RH.Certificates.Logarithms.LogBudget
/-! The list of admissible tests is fixed before pricing. The two scalar
weights are nonnegative rationals with sum at most one. Only edges require numerical bounds. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.Watch
open ExactPrice
variable {K : Type} [Field K] (Z : Kit K)
open Certified.RationalRead.LocalBound.FiniteDemand

/-- Charge for one shared binary digit at precisely the nonconstant sites.
The four prices in the test are read from the same row. -/
def pairTest {α : Type*} (z x y fee : α) : ExactPrice.Test α :=
  .either (.le (.var z) (.plus (.var x) (.var fee)))
    (.le (.var z) (.plus (.var y) (.var fee)))

lemma pair_iff {α : Type*} (z x y fee : α) (δ : ℝ) (w : α → ℝ) :
    (pairTest z x y fee).holds δ w ↔ w z ≤ max (w x) (w y) + w fee + δ := by
  simp only [pairTest,ExactPrice.Test.holds,ExactPrice.Test.le_ok,Lin.eval,
    sub_le_iff_le_add',←max_add_add_right,le_max_iff]

inductive Recipe : ExactPrice.Test (Obj K Plane) → Prop
  | restrict {x y : Obj K Plane} (h : x.Res y) : Recipe (.le (.var y) (.var x))
  | multiply {x y : Obj K Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
      Recipe (.eq (.var (x*y)) (.plus (.var x) (.var y)))
  | linear {J : Type} [Nonempty J] (x : Obj K J) (f g : J → Plane)
      {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
      Recipe (.le (.var (Obj.map ((a:ℝ) • f + (b:ℝ) • g) x))
        (.plus (.mul a (.var (Obj.map f x))) (.mul b (.var (Obj.map g x)))))
  | wire (a b : Plane) (A : Type) [Finite A]
      (q r : ℚ) (l : q ≤ dist a b) (h : dist a b ≤ r) :
      Recipe (.both (.le (.mul q (.log (Nat.card A))) (.var (Raw.edge K a b A).obj))
        (.le (.var (Raw.edge K a b A).obj) (.mul r (.log (Nat.card A)))))
  | binary {X : Type} [Finite X] (L : Layout Plane X) (T U : X → K) (nz : T+U ≠ 0) :
      Recipe (pairTest (ticket L (T+U)) (ticket L T) (ticket L U)
        (sharedBit K L.finite_supp.toFinset))

end Certified.Watch
end
