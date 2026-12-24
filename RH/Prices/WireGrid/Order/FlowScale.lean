module
public import RH.Prices.Supply.Registered
public import RH.Prices.WireGrid.Second.EndExclude

/-! The complete fixed power list, including its scale, is chosen before
the old child is interpreted. The grid rule still has only one child. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open FiniteStock Shifts Shifts.Second WireGrid
open scoped Classical
namespace FiniteStock.Flow
variable {K ι I : Type} [Field K] [Fintype ι] [Nonempty ι] [Fintype I]
  [NumberField K] [TensorHeight.Rows K] {n : ℕ}

theorem issue (t : Ticket K ι I n) (A : Arms ι I) (q : ℚ) (d : ℕ)
    (V : Menu K (Base ι I)) (hq : 0 < q) (hd : 0 < d)
    (links : ∀ x y, t.r < t.table.wire x y)
    (room : t.table.L + (∑ e, A.bill t.table e) < (Fintype.card (ι × ι):ℚ)*q)
    (stock : Supply t.fixed A id V (d*q)) (old : Cert (lhs t.test.list) (rhs t.test.list)) :
    Cert (Menu.single (net K (Far.ends (univ : Finset (ι × ι)).toList
      (Sum.inr : Far.End ι → Base ι I))) (net_ne K _) ^ d) V := by
  let data : Frame K ι (Base ι I) V :=
    ⟨I,inferInstance,n,t,A,id,q,d,hq,hd,links,room,stock⟩
  exact grid_checked data old

end FiniteStock.Flow
end
