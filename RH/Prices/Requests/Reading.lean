module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.TrialRows
public import RH.Tensor.Edges.EdgeCharge
public import RH.Prices.Requests.AllSites
public import RH.Bounds.Demand.GridLaw

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K I : Type} [Field K] [Fintype I] {B : Kit K} {X : I → Plane}
  {T : Obj K I} {b : ℝ}

/-- A family indexed by finite lists of atomic requests. The cost of a single
object in one answer need not agree with its cost in the next answer. -/
structure Replies (B : Kit K) (X : I → Plane) extends
    MovingEdges B (fun i j => dist (X i) (X j)) (atTop : Filter (Requests B I)) where
  zero (w) : price w 0 = 0
  nn (w x) : 0 ≤ price w x
  two (w i j) : price w (Raw.edge K i j (Fin 2)).obj = dist (X i) (X j)

open Requests

/-- Collect finite exact answers. Only the two-letter edges have a prescribed
value on every page. A requested product or comparison holds eventually. -/
def Replies.ofPages (s : Requests B I → Finset (Item K I)) (z : ∀ w, Point (↥(s w)))
    (h : ∀ w, Tests X (s w) (asks w) 0 (paint (s w) (z w)))
    (present : ∀ i, Menu.Atom i → ∀ᶠ w in atTop, i ∈ s w) : Replies B X := by
  let v (w) := paint (s w) (z w)
  let price (w) (x : Obj K I) := if n : x ≠ 0 then v w (Menu.single x n) else 0
  have one (w) {x} (n : x ≠ (0 : Obj K I)) : price w x = v w (Menu.single x n) :=
    dite_eq_left n
  have zero (w) : price w 0 = 0 := by simp [price]
  have nn (w x) : 0 ≤ price w x := by
    by_cases n : x = 0
    · rw [n,zero]
    rw [one w n]
    by_cases hi : Menu.single x n ∈ s w
    · exact neg_nonpos.mp ((h w).1 _ hi)
    simp [v,paint,hi]
  have ok : Local B atTop price := by
    refine ⟨Eventually.of_forall zero,fun x => Eventually.of_forall fun w => nn w x,?_,?_⟩
    · intro x y hx hy
      have hi := Menu.atom hx
      have hj := Menu.atom hy
      filter_upwards [present _ hi,present _ hj,present _ (Menu.atom_mul hi hj)] with w a b c
      rw [one w (mul_ne_zero hx hy),one w hx,one w hy,Menu.single_mul hx hy]
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ((h w).2.1 _ a _ b c))
    intro x hx t ht law
    have incl : ∀ᶠ w in atTop, t ⊆ s w :=
      (eventually_all_finite t.finite_toSet).mpr fun j hj => present j (ht j hj)
    filter_upwards [present _ (Menu.atom hx),incl,asked _ t law] with w a b c
    obtain ⟨j,m,k⟩ := (h w).2.2.1 (Menu.single x hx,t) c a b
    obtain ⟨y,hy,rfl⟩ := ht j m
    exact ⟨_,m,y,rfl,(one w hx).trans_le ((sub_nonpos.mp k).trans_eq (one w hy).symm)⟩
  have fixed (w i j) : price w (Raw.edge K i j (Fin 2)).obj = dist (X i) (X j) :=
    (one w (Raw.edge_ne _ _ _ _)).trans (sub_eq_zero.mp (abs_nonpos_iff.mp ((h w).2.2.2 i j)))
  exact ⟨⟨price,ok,fun i j => tendsto_const_nhds.congr fun w => (fixed w i j).symm⟩,
    zero,nn,fixed⟩

end Certified.Kit.LocalSheet
end
