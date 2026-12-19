module
public import RH.Prices.Layer.StockHyp
public import RH.Prices.Purchases.BuyLowerTest

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
open Filter ShortFit
noncomputable section
namespace Certified.Query
variable {K I S X : Type} [Field K] [NumberField K] [Rows K] [Fintype I]
  [Finite S] [Fintype X] (a : Query K I S X)

theorem holds_rows (old : a.m.Allows Menu.Allowed) : FiniteStock.Holds a.shape := by
  intro q
  have same : a.m.T = a.T * a.Y := a.same
  have nz : a.T * a.Y ≠ 0 := by rw [←same]; exact a.m.nz
  have ord := a.m.rows_lower old ⟨q.rows,q.live,q.laws⟩
  filter_upwards [ord,q.laws.mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
    with u lo prod near cap
  have le := lo (fun i j => near i j (Finset.mem_univ _))
  change u (a.T*a.Y) = u a.T + u a.Y at prod
  rw [same,prod] at le
  change u a.Y ≤ (a.y:ℝ)+1/16 at cap
  change (a.j:ℝ)-1/8 ≤ u a.T
  unfold y at cap
  push_cast at cap
  linarith only [le,cap]
end Certified.Query
