-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.WireGrid.Data.WireSale
public import RH.Prices.WireGrid.Data.FarData
public import RH.Tensor.Comparison.Menus

/-! The predecessor collects a finite list of comparisons. Each
finite row checks the same alternative in the upper comparison. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open FiniteStock.WireGrid
open scoped Classical
namespace FiniteStock.Flow
variable {K ι I : Type} [Field K]

structure Test (K ι : Type) [Field K] where
  columns : Finset (Menu K ι)
  asks : Finset (Menu K ι × Finset (Menu K ι))
  live : ∀ q ∈ asks, q.2.Nonempty

def Test.list (b : Test K ι) : List (Menu K ι × Menu K ι) :=
  b.asks.attach.toList.map fun q => (q.val.1,q.val.2.sup' (b.live _ q.property) id)

def lhs (l : List (Menu K ι × Menu K ι)) : Menu K ι := (l.map fun q => q.1 ⊔ q.2).prod
def rhs (l : List (Menu K ι × Menu K ι)) : Menu K ι := (l.map Prod.snd).prod

def Test.Pass (b : Test K ι) (p : Menu K ι → ℝ) :=
  (∀ i ∈ b.columns, 0 ≤ p i) ∧
  (∀ i ∈ b.columns, ∀ j ∈ b.columns, i*j ∈ b.columns → p (i*j) = p i + p j) ∧
  (∀ q ∈ b.asks, q.1 ∈ b.columns → q.2 ⊆ b.columns → ∃ j ∈ q.2, p q.1 ≤ p j)

def wire (K : Type) [Field K] (i j : ι) :=
  Menu.single (Raw.edge K i j (Fin 2)).obj (Raw.edge_ne _ _ _ _)

/-- Only the displayed finite columns of p occur. Each price is the
price of one menu, so coincident columns have the same value. -/
def Test.Reject (b : Test K ι) (T : Obj K ι) (u : ℚ) (Q : Finset (Obj K ι × ℚ))
    (E : List (ι × ι)) (θ γ : ℚ) :=
  ∀ p : Menu K ι → ℝ, b.Pass p →
    (∀ nz, p (Menu.single T nz) ≤ u) →
    (∀ y ∈ Q, ∀ nz, p (Menu.single y.1 nz) ≤ y.2 + 2*(θ:ℝ)) →
    (γ:ℝ)-θ ≤ (E.map fun e => p (wire K e.1 e.2)).sum → False

end FiniteStock.Flow
end
