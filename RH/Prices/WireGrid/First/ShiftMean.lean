module
public import RH.Prices.WireGrid.First.ShiftDirections
public import RH.Prices.WireGrid.Cells.WireNet
public import RH.Prices.WireGrid.Average.CubePeriod
import Mathlib.Tactic.Linarith

/-! All tensor legs use one column. The only other alignment required
for a wire is a translation by one in its own coordinate. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]

/-- The type of functions on a pair has two definitionally different finite
enumerations. Their cardinal and their sums are unchanged. -/
private lemma bound_pair {E : Type} [Fintype E] {n : ℕ} (e : E)
    (f : Fintype (Index E n)) {val cap : ℝ} {cost : Index E n → ℝ}
    (mean : letI := f
            (Fintype.card (Index E n):ℝ)*val ≤ ∑ j, cost j)
    (pay : ∀ j, cost j ≤ last e j ((n+1:ℝ)*cap)) : val ≤ cap := by
  rw [Subsingleton.elim f (Pi.instFintype : Fintype (Index E n))] at mean
  exact bound_step (n:=n) (val:=val) (cap:=cap) (cost:=cost) e mean pay

abbrev Rotations {R Y : Type} [Fintype R] [AddCommGroup R]
    (C : Rows K (I ⊕ Y)) (site : Y → R → I) :=
  CubeMean.Shifts C (fun y (g : Multiplicative R) => site y g.toAdd)

theorem rotateColumns {E Y : Type} [Fintype E] [DecidableEq E] [Fintype I] [Fintype Y] {n : ℕ}
    (A : Rows K I) (site : Y → Index E n → I) (dyadic : ∃ b : ℕ, n+1 = 2^b) :
    ∃ C : Rows K (I ⊕ Y), Settled C.rows id ∧ Preserves A.rows Sum.inl C.rows ∧
      Rotations C site := by
  obtain ⟨b,hb⟩ := dyadic
  exact CubeMean.binary A (fun y (g : Translations E n) => site y g.toAdd)
    unitStep b (fun e => by rw [← hb]; exact period e)
    (fun g => ⟨fun e => (g.toAdd e).val, directions g⟩)

theorem mean_pair {R Y : Type} [Fintype R] [AddCommGroup R] {C : Rows K (I ⊕ Y)}
    {site : Y → R → I}
    (avg : Rotations C site) (x y : Y) (r : Multiplicative R) :
    ∀ᶠ p in C.rows, (Fintype.card R : ℝ) * distTable p (.inr x) (.inr y) ≤
      ∑ i : R, distTable p (.inl (site x (r.toAdd + i))) (.inl (site y i)) := by
  let place (b : Bool) := if b then x else y
  let order (b : Bool) := if b then r else 1
  filter_upwards [avg.cost (Raw.edge K true false (Fin 2)).obj place order] with p test
  rw [← Fintype.card_congr (Multiplicative.toAdd : Multiplicative R ≃ R),
    ← Equiv.sum_comp (Multiplicative.toAdd : Multiplicative R ≃ R)]
  simpa only [mapped,Function.comp_apply,place,order,ite_true,Bool.false_eq_true,ite_false,
    toAdd_mul,toAdd_one,zero_add] using test

abbrev Space (I ι : Type) (n : ℕ) := I ⊕ Place ι n

def atSlot {n : ℕ} (j : Slots ι n) (x : ι) : Space I ι n := Sum.inr (j,x)

namespace Chart
variable [Fintype ι] {n : ℕ} {R : Chart ι I n}
  {B : Rows K (Space I ι n)}
local notation "up" => (Sum.inl : I → Space I ι n)

lemma same (avg : Rotations B R.site) (V : Obj K ι) (j : Slots ι n) (c : ℝ) :
    ∀ᶠ p in B.rows, (∀ i, p (Obj.map (up ∘ R.cell j i) V) ≤ c) →
      p (Obj.map (atSlot j) V) ≤ c := by
  filter_upwards [avg.cost V (fun x => (j,x)) (fun _ => 1)] with p test prices
  simp only [one_mul] at test
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Multiplicative (Slots ι n)):ℝ) by positivity)
  refine test.trans ((sum_le_sum (s:=univ) (g:=fun _ => c) (fun i _ => prices i.toAdd)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

variable [Fintype I]

lemma touch (avg : Rotations B R.site) (e : ι × ι) (j : Slots ι n) :
    ∀ᶠ p in B.rows, j e ≠ Fin.last n →
      distTable p (atSlot j e.2) (atSlot (cycle e j) e.1) ≤ 0 := by
  filter_upwards [B.meaning,mean_pair avg (j,e.2) (cycle e j,e.1) 1]
    with p metric test inside
  simp only [toAdd_one, zero_add, R.meet e j inside, metric.self, sum_const_zero] at test
  exact nonpos_of_mul_nonpos_right test (by positivity)

def Wires (R : Chart ι I n) (p : Obj K (Space I ι n) → ℝ) :=
  ∀ x y, distTable p (up x) (up y) ≤ (R.wire x y:ℝ)

omit [Fintype I] in
lemma charge {p : Obj K (Space I ι n) → ℝ} (metric : IsPseudo (distTable p))
    (wires : R.Wires p) (e : ι × ι) (j i : Slots ι n) :
    distTable p (up (R.site (j,e.1) (cycle e i))) (up (R.site (j,e.2) i)) ≤
      last e i ((n+1:ℝ)*(R.upper e:ℝ)) := by
  rw [R.swap j (cycle e i) e.1,R.swap j i e.2,last]
  split
  · rename_i wrap
    refine (wires _ _).trans ?_
    exact_mod_cast R.stretch e i wrap j
  · rename_i interior
    rw [R.meet e i interior,metric.self]

lemma segment (avg : Rotations B R.site) (e : ι × ι) (j : Slots ι n) :
    ∀ᶠ p in B.rows, R.Wires p →
      distTable p (atSlot j e.1) (atSlot j e.2) ≤ (R.upper e:ℝ) := by
  filter_upwards [B.meaning,mean_pair avg (j,e.1) (j,e.2) (unitStep e)]
    with p metric test wires
  have rot (i : Slots ι n) : (unitStep e : Translations (ι × ι) n).toAdd + i = cycle e i :=
    rotate e (Multiplicative.ofAdd i)
  simp only [rot] at test
  exact bound_pair (n:=n) (E:=ι × ι) e (Pi.instFintype : Fintype (Slots ι n))
    (val:=distTable p (atSlot j e.1) (atSlot j e.2)) (cap:=(R.upper e:ℝ))
    (cost:=fun i => distTable p (up (R.site (j,e.1) (cycle e i))) (up (R.site (j,e.2) i)))
    test (charge metric wires e j)

omit [Fintype I] in
lemma endpoints (avg : Rotations B R.site) (e : ι × ι) (j : Slots ι n) :
    ∀ᶠ p in B.rows, R.Wires p → j e = Fin.last n →
      distTable p (atSlot (cycle e j) e.1) (up (R.left e)) +
      distTable p (atSlot j e.2) (up (R.right e)) ≤ (R.arms e:ℝ) := by
  filter_upwards [avg.dist (cycle e j,e.1) (R.left e),avg.dist (j,e.2) (R.right e)]
    with p left right wires wrap
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Multiplicative (Slots ι n)):ℝ) by positivity)
  rw [mul_add]
  refine (add_le_add left right).trans ?_
  rw [←sum_add_distrib]
  refine (sum_le_sum (s:=univ) (g:=fun _ => (R.arms e:ℝ)) (fun i _ =>
    (add_le_add (wires _ _) (wires _ _)).trans ?_)).trans_eq ?_
  · exact_mod_cast R.total e j wrap i.toAdd
  rw [sum_const,card_univ,nsmul_eq_mul]

set_option maxHeartbeats 800000 in
theorem one_shift (avg : Rotations B R.site) :
    ∀ᶠ p in B.rows, R.Wires p → (R.L:ℝ) ≤ p (Obj.map up (WireGrid.net K R.ends)) →
      ∃ j : Slots ι n, (∀ e : ι × ι, distTable p (atSlot j e.1) (atSlot j e.2) ≤ (R.upper e:ℝ)) ∧
        (R.γ:ℝ) ≤ ∑ e : ι × ι, distTable p (atSlot j e.1) (atSlot j e.2) := by
  filter_upwards [B.meaning,
    eventually_all.mpr fun e => eventually_all.mpr (touch avg e),
    eventually_all.mpr fun e => eventually_all.mpr (segment avg e),
    eventually_all.mpr fun e => eventually_all.mpr (endpoints avg e),
    WireGrid.net_price B (R.ends.map (Prod.map up up))]
      with p metric matchings upper arms bill wires high
  have budget : (n+1:ℝ)*R.γ + (∑ e, (R.arms e:ℝ)) ≤ (R.L:ℝ) := by exact_mod_cast R.room
  have lower : (R.L:ℝ) ≤ ∑ e, distTable p (up (R.left e)) (up (R.right e)) := by
    rw [WireGrid.net_map,bill] at high
    simpa only [WireGrid.length,ends,List.map_map,Function.comp_apply,Prod.map,
      sum_map_toList] using high
  obtain ⟨j,heavy⟩ := common (n:=n) metric (up ∘ R.left) (up ∘ R.right)
    (fun e j => atSlot j e.1) (fun e j => atSlot j e.2) (fun e => R.arms e) R.γ
    matchings (fun e j => arms e j wires) (budget.trans lower)
  exact ⟨j,fun e => upper e j wires,heavy⟩

end Chart
end FiniteStock.Shifts
end
