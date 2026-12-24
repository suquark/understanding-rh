module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Stable
public import RH.Prices.WireGrid.Order.FlowCheck

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open FiniteStock.Flow
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
variable {K S : Type} [Field K]

/-- In the grid case the induction hypothesis supplies the old comparison.
All the other assumptions come from the finite table attached to that node. -/
theorem Derives.check {X Y : Menu K S} (h : Derives X Y) : Cert X Y := by
  induction h with
  | grid d old ih =>
    exact ⟨.grid d old, d.valid ih⟩
  | localMap h => exact .localMap h
  | plus L t g h V z v => exact .plus L t g h V z v
  | comp _ _ a b => exact .comp a b
  | extend z _ a => exact Cert.laws.mul_right z a
  | join _ _ a b => exact Cert.laws.sup_le a b
  | reduceAt r _ a => exact Cert.reduce r a
  | place _ A f off a => exact ⟨.place a.tree A f off, Menu.relocate a.sound f⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace FiniteStock.Flow
variable {K ι I : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
    [Fintype ι] [Nonempty ι] [Fintype I] {V : Menu K I}

theorem grid_checked (d : Frame K ι I V) (old : Cert (lhs d.b.list) (rhs d.b.list)) :
    Cert d.out V :=
  Derives.check (.grid d old.tree)

end FiniteStock.Flow
end
