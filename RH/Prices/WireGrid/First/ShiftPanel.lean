module
public import RH.Prices.WireGrid.First.ShiftMean
public import RH.Prices.WireGrid.First.ShiftTicket
public import RH.Prices.WireGrid.Order.FlowPanel
public import RH.Prices.Market.RowBuy
public import RH.Prices.WireGrid.Words.WireMenu

/-! Transfer the upper bounds to all translated readings, then choose one
shift for every test in the predecessor. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]
open WireGrid Flow
namespace Chart
variable [Fintype ι] {n : ℕ}

variable {R : Chart ι I n} {A : Rows K I} {B : Rows K (Space I ι n)}
local notation "up" => (Sum.inl : I → Space I ι n)

lemma inputs (avg : Rotations B R.site) (old : Preserves A.rows up B.rows)
    (V : Obj K ι) (c : ℚ)
    (paid : ∀ j i, ∀ᶠ p in A.rows, p (Obj.map (R.cell j i) V) ≤ (c:ℝ)) :
    ∀ᶠ p in B.rows, ∀ j : Slots ι n, p (Obj.map (atSlot j) V) ≤ (c:ℝ) := by
  refine eventually_all.mpr fun j => ?_
  have read (i : Slots ι n) : ∀ᶠ p in B.rows, p (Obj.map (up ∘ R.cell j i) V) ≤ (c:ℝ) := by
    have h := old.le (.var (Obj.map (R.cell j i) V)) (.fixed (c:ℝ)) (paid j i)
    filter_upwards [h] with p h
    rw [←Obj.map_map]
    exact h
  filter_upwards [same avg V j c,eventually_all.mpr read] with p h holds
  exact h holds

variable [Fintype I]

lemma roads (old : Preserves A.rows up B.rows)
    (fee : ∀ x y, ∀ᶠ p in A.rows, distTable p x y ≤ (R.wire x y:ℝ)) :
    ∀ᶠ p in B.rows, R.Wires p := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  have h := old.le (.var (Raw.edge K x y (Fin 2)).obj) (.fixed (R.wire x y:ℝ)) (fee x y)
  filter_upwards [h] with p h
  rw [←mapped p x y]
  exact h

omit [Fintype I] in
lemma passes (b : Test K ι) (old : Cert (lhs b.list) (rhs b.list))
    (B : Rows K (Space I ι n)) :
    ∀ᶠ p in B.rows, ∀ j : Slots ι n, b.Pass (pay (p ∘ Obj.map (atSlot j))) :=
  eventually_all.mpr fun j => eventually_map.mp (b.passes old (viewed B (atSlot j)))

set_option maxHeartbeats 800000 in
theorem refuse [Nonempty I] {b : Test K ι} {Q : Finset (Obj K ι × ℚ)}
    (reject : R.Refuses b Q) (previous : Cert (lhs b.list) (rhs b.list)) (A : Rows K I)
    (paid : ∀ q ∈ Q, ∀ j i, ∀ᶠ p in A.rows, p (Obj.map (R.cell j i) q.1) ≤ (q.2:ℝ))
    (fee : ∀ x y, ∀ᶠ p in A.rows, distTable p x y ≤ (R.wire x y:ℝ))
    (high : ∀ᶠ p in A.rows, (R.L:ℝ) ≤ p (net K R.ends)) : False := by
  obtain ⟨C,_,old,avg⟩ := rotateColumns A R.site R.dyadic
  have caps := (eventually_all_finset Q).mpr fun q hq =>
    inputs avg old q.1 q.2 (paid q hq)
  have base : ∀ᶠ p in C.rows, (R.L:ℝ) ≤ p (Obj.map up (net K R.ends)) :=
    old.le (.fixed (R.L:ℝ)) (.var (net K R.ends)) high
  have bad : ∀ᶠ _ in C.rows, False := by
    filter_upwards [caps,base,roads old fee,one_shift avg,passes b previous C]
      with p upper lower rail pick pass
    obtain ⟨j,top,low⟩ := pick rail lower
    refine reject _ (pass j) ?_ ?_ ?_
    · intro q hq nz
      rw [pay_single]
      exact upper q hq j
    · intro e
      simp only [Flow.wire,pay_single,Function.comp_apply,mapped]
      exact top e
    simp only [Flow.wire,pay_single,Function.comp_apply,mapped]
    exact low
  exact bad.exists.choose_spec

end Chart
end FiniteStock.Shifts
end
