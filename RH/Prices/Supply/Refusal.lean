module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Compile
public import RH.Prices.Derivation.Bands
public import RH.Geometry.Grid.Plane

/-! A failed price test stores its rational threshold and the finite
conditions that rule out every cheaper reading. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open GridApprox Cube
open scoped Classical Pointwise
namespace Certified
variable {K S : Type} [Field K]

structure LowerTest (K S : Type) [Field K] [Fintype S] where
  n : ℕ
  trial : Numeric.Trial S n
  item : Fin n → Menu K S
  k : Fin n
  T : Obj K S
  nz : T ≠ 0
  target : item k = single T nz
  atoms : ∀ i, Atom (item i)
  edges : ∀ i j, item (trial.edge i j) =
    single (Raw.edge K i j (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  products : ∀ r ∈ trial.products, item r.2.2 = item r.1 * item r.2.1
  u : S → Site
  δ : ℚ
  pos : 0 < δ
  value : ℚ
  result : (trial.page u δ k value).reject = true

namespace LowerTest
variable [Fintype S] (a : LowerTest K S)

def asks := a.trial.tests.toList.map fun r => (a.item r.1,r.2.image a.item)
def Allows (C : Rules K S) := ∀ r ∈ a.asks, C r.1 r.2
def accepts (p : S → S → ℝ) :=
  ∀ i j, |p i j - dist (position (a.u i)) (position (a.u j))| ≤ (a.δ:ℝ)

end LowerTest
end Certified
