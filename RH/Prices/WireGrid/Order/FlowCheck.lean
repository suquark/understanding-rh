module
public import RH.Prices.WireGrid.Direct.DirectPaid
public import RH.Prices.WireGrid.Direct.DirectOrder
public import RH.Prices.WireGrid.Second.CableCosts
public import RH.Prices.WireGrid.Second.CableSupply

/-! Keep the same finite rule, including its one child and its fixed
power supply. The permutation copies depend only on the requested height
and are connected before applying any of the column projections. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open scoped Classical Pointwise
namespace FiniteStock.Flow
open Shifts Shifts.Second WireGrid
variable {K ι I : Type} [Field K] [Fintype ι] [Nonempty ι] [NumberField K]
    [TensorHeight.Rows K] {V : Menu K I}

set_option maxHeartbeats 950000 in
theorem Frame.valid (d : Frame K ι I V) (old : Cert (lhs d.b.list) (rhs d.b.list)) :
    Menu.R d.out V := by
  let _ := d.finite
  let _ : Nonempty d.J := ⟨d.ticket.table.left (Classical.arbitrary _)⟩
  obtain ⟨h,hh,W,got,pay⟩ := d.ticket.direct_funded old
  unfold Frame.out
  apply Direct.applyOrder _ d.copies
  intro S _ _ f z _
  let m := lastIndex d.ticket d.A d.q z
  let M := Fintype.card (Cable.Perms ι m)
  let k := f ∘ d.k
  let U := ∏ π : Cable.Perms ι m, Cable.batch d.ticket.table W h k π
  have wired := Cable.stitch_map m (fun e => d.k (.inr e)) f got
  have pos : 0 < h * lanes ι m * M := Nat.mul_pos (Nat.mul_pos hh (lanes_pos ..)) Fintype.card_pos
  refine ⟨S ⊕ Cable.Y ι d.J m,inferInstance,Sum.inl,h*lanes ι m*M,U,
    Sum.inl_injective,pos,wired,Slot ι m,inferInstance,inferInstance,Cable.χ k,
    Cable.tariff d.ticket.fixed d.A k,d.q,d.ticket.r,M*totalCost d.ticket d.A h m,
    fun _ _ => rfl,Cable.packs (d.powers.relocate f) d.links d.copies d.price,
    d.ticket.positive.le,?_,Cable.capacity d.room hh z⟩
  exact Cable.cost d.ticket d.A k hh
    (fun c => pay _ _ _ (Cable.read d.ticket d.A k c))

end FiniteStock.Flow
end
