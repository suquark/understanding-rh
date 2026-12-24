module
public import RH.Prices.WireGrid.First.ShiftTicket

/-! The original grid constructor keeps one finite input and one child.
The input specifies the first translation test and the fixed powers for
the second comparison. It contains no terms indexed by the final height. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open FiniteStock WireGrid Shifts Shifts.Second
open scoped Classical
namespace FiniteStock.Flow

structure Frame (K ι I : Type) [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K]
    (V : Menu K I) where
  J : Type
  finite : Fintype J
  n : ℕ
  ticket : Ticket K ι J n
  A : Arms ι J
  k : Base ι J → I
  q : ℚ
  d : ℕ
  price : 0 < q
  copies : 0 < d
  links : ∀ x y, ticket.r < ticket.table.wire x y
  room : ticket.table.L + (∑ e, A.bill ticket.table e) < (Fintype.card (ι × ι):ℚ)*q
  powers : Supply ticket.fixed A k V (d*q)

variable {K ι I : Type} [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K]
  {V : Menu K I}

def Frame.b (x : Frame K ι I V) := x.ticket.test

def Frame.out (x : Frame K ι I V) :=
  Menu.single (net K (Far.ends (Finset.univ : Finset (ι × ι)).toList
    (fun e => x.k (.inr e)))) (net_ne K _) ^ x.d

end FiniteStock.Flow
end
