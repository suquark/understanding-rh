module
public import RH.Prices.WireGrid.Second.EndSupply
public import RH.Prices.WireGrid.Data.SingleTest
public import RH.Prices.Height.Reserve

/-! Input data only. Neither the witness power nor a comparison proof
occurs in this table. All inequalities use integers or rational numbers. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open scoped Classical
namespace FiniteStock.Shifts
open Flow
variable {K I ι : Type} [Field K]

def bundle (T : Obj K ι) (u : ℚ) (Q : Finset (Obj K ι × ℚ))
    (a : ι → ι) (b : ℕ) (τ : ℚ) : Finset (Obj K ι × ℚ) :=
  insert (T,u) (Q.image fun y => (Obj.map a y.1,(b:ℚ)*(y.2+τ)))

namespace Chart
variable [Fintype ι] {n : ℕ}

/-- A finite rejection with only rational constants. The listed objects
include the target and all the inputs put at their amplified sites. -/
def Refuses (R : Chart ι I n) (b : Test K ι) (Q : Finset (Obj K ι × ℚ)) :=
  ∀ p : Menu K ι → ℝ, b.Pass p →
    (∀ q ∈ Q, ∀ nz, p (Menu.single q.1 nz) ≤ q.2) →
    (∀ e : ι × ι, p (Flow.wire K e.1 e.2) ≤ R.upper e) →
    (R.γ:ℝ) ≤ (∑ e : ι × ι, p (Flow.wire K e.1 e.2)) → False

def tests (R : Chart ι I n) (Q : Finset (Obj K ι × ℚ)) : Finset (Obj K ι × ℚ) :=
  Q ∪ (univ.image fun e : ι × ι => ((Raw.edge K e.1 e.2 (Fin 2)).obj,R.upper e))

/-- Keep precisely the old Test.Reject predicate with the true target.
The input and distance tolerances have already been included in the quotes. -/
lemma rejection (R : Chart ι I n) (b : Test K ι) (T : Obj K ι) (u : ℚ)
    (Q : Finset (Obj K ι × ℚ)) :
    R.Refuses b (insert (T,u) Q) ↔
      b.Reject T u (R.tests Q) (univ : Finset (ι × ι)).toList 0 R.γ := by
  constructor
  · intro denied p ok goal prices high
    simp only [Rat.cast_zero,mul_zero,add_zero] at prices
    simp only [Rat.cast_zero,sub_zero,sum_map_toList] at high
    refine denied p ok ?_ ?_ high
    · intro q hq nz
      rcases mem_insert.mp hq with rfl|other
      · exact goal nz
      exact prices q (mem_union_left _ other) nz
    intro e
    exact prices _ (mem_union_right _ (mem_image_of_mem
      (fun d : ι × ι => ((Raw.edge K d.1 d.2 (Fin 2)).obj,R.upper d)) (mem_univ e)))
      (Raw.edge_ne _ _ _ _)
  intro denied p ok prices wires high
  refine denied p ok (fun h => prices _ (mem_insert_self ..) h) ?_ ?_
  · intro q hq nz
    rw [Rat.cast_zero,mul_zero,add_zero]
    rcases mem_union.mp hq with old|edge
    · exact prices _ (mem_insert_of_mem old) nz
    obtain ⟨e,_,rfl⟩ := mem_image.mp edge
    exact wires e
  simpa only [Rat.cast_zero,sub_zero,sum_map_toList] using high

end Chart

structure Ticket (K ι I : Type) [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K]
    (n : ℕ) where
  T : Obj K ι
  Q : Finset (Obj K ι × ℚ)
  a : ι → ι
  r : ℚ
  u : ℚ
  τ : ℚ
  b : ℕ
  test : Test K ι
  table : Chart ι I n
  positive : 0 < r
  cap : 1 ≤ u
  slack : 0 < τ
  scale : 0 < b
  endpoint : 0 < table.L
  nonnegative : ∀ q ∈ Q, 0 ≤ q.2
  enough : ∀ q ∈ Q, r*(Reserve.cost q.1:ℚ) ≤ b*(τ/2)
  links : ∀ x y, r ≤ table.wire x y
  sale : WireTicket.Sale Q r T u
  refuse : test.Reject T u (table.tests (Q.image fun y => (Obj.map a y.1,(b:ℚ)*(y.2+τ))))
    (univ : Finset (ι × ι)).toList 0 table.γ

def Ticket.list [Fintype ι] [NumberField K] [TensorHeight.Rows K] {n : ℕ} (t : Ticket K ι I n) :=
  bundle t.T t.u t.Q t.a t.b t.τ

abbrev Ticket.fixed [Fintype ι] [NumberField K] [TensorHeight.Rows K] {n : ℕ} (t : Ticket K ι I n) :
    Second.Inputs K ι I n := ⟨t.Q,t.a,t.r,t.τ,t.b,t.table⟩

end FiniteStock.Shifts
end
