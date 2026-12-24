-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.WireGrid.Order.FlowPanel
public import RH.Prices.Requests.TargetBounds
public import RH.Geometry.Reflection.Separation.StickRules

/-! Retain the failed finite system, together with the certificates for
its alternatives. A single margin relaxes all prices and distances. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open GridApprox Book Schedule Tensor.Tropical.Units OneTarget FinitePrice
open Certified.Watch FiniteStock
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet.Coupling
open Requests
variable {K I : Type} [Field K]

theorem blocked (tests : Finset (Obj K Plane × ℝ))
    (live : ∀ z ∈ tests, z.1 ≠ 0)
    (high : ∀ᶠ p in basic (allowedKit K), ¬ ∀ z ∈ tests, p z.1 ≤ z.2)
    (S : Finset Plane) :
    ∃ d : Sites (1 : Obj K Plane), S ⊆ d.P ∧
      ∃ (b : Flow.Test K d.SlotOf) (η : ℝ), 0 < η ∧
        Cert (Flow.lhs b.list) (Flow.rhs b.list) ∧
        ∀ p : Menu K d.SlotOf → ℝ, b.Pass p →
          (∀ i j, |p (edgeQuery K i j) - dist (d.X i) (d.X j)| ≤ η) →
          (∀ y ∈ tests, ∀ nz, p (Menu.single (Obj.map d.index y.1) nz) ≤ y.2 + η) → False := by
  obtain ⟨V,H⟩ := high
  let R := tests.biUnion fun z => z.1.finite_supp.toFinset
  let d := Sites.add (1 : Obj K Plane) (V ∪ S ∪ R)
  have inc : V ∪ S ∪ R ⊆ d.P := Sites.subset _ _
  have old : V ∪ S ⊆ d.P := Finset.subset_union_left.trans inc
  refine ⟨d,Finset.subset_union_right.trans old,?_⟩
  by_contra no
  let W := Requests (allowedKit K) d.SlotOf
  have nz (i : ↥tests) : Obj.map d.index i.val.1 ≠ 0 := by simpa using live _ i.property
  let target (i : ↥tests) := Menu.single _ (nz i)
  let E := Finset.univ.image (fun p : d.SlotOf × d.SlotOf => edgeQuery K p.1 p.2)
  let s (w : W) := Finset.univ.image target ∪ (items w ∪ E)
  have edge (w : W) (i j) : edgeQuery K i j ∈ s w :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_univ _,rfl⟩))
  have present (i) (hi : Menu.Atom i) : ∀ᶠ w : W in atTop, i ∈ s w :=
    (Requests.add i hi).mono fun _ a => Finset.mem_union_right _ (Finset.mem_union_left _ a)
  have fill (w : W) : ∃ z : Point (↥(s w)), Tests d.X (s w) (asks w) 0 (paint (s w) z) ∧
      ∀ i : ↥tests, paint (s w) z (target i) - i.val.2 ≤ 0 := by
    have bounds : FiniteTest (fun ε z => ∀ i : ↥tests,
        paint (s w) z (target i) - i.val.2 ≤ ε) :=
      FiniteTest.all fun i => ((paid_coord (s w) (target i)).sub (.const i.val.2)).test
    apply ((batch d.X (s w) (asks w)).both bounds).exact_table
    intro η pos
    by_contra failed
    have ok (q) (hq : q ∈ asks w) : Menu.Allowed q.1 q.2 := valid w q hq
    let b : Flow.Test K d.SlotOf := ⟨s w,asks w,fun q hq => (ok q hq).choose⟩
    refine no ⟨b,η,pos,b.pack ok,?_⟩
    intro p pass fit paid
    apply failed
    let z : Point (↥(s w)) := fun i => p i.val
    have val (i) (hi : i ∈ s w) : paint (s w) z i = p i := dite_eq_left hi
    refine ⟨z,⟨?_,?_,?_,?_⟩,?_⟩
    · intro i hi
      rw [val _ hi]
      exact (neg_nonpos.mpr (pass.1 _ hi)).trans pos.le
    · intro i hi j hj h
      rw [val _ h,val _ hi,val _ hj,pass.2.1 i hi j hj h,sub_self,abs_zero]
      exact pos.le
    · intro q hq hi sub
      obtain ⟨j,hj,k⟩ := pass.2.2 q hq hi sub
      exact ⟨j,hj,by rw [val _ hi,val _ (sub hj)]; exact (sub_nonpos.mpr k).trans pos.le⟩
    · intro i j
      rw [val _ (edge w i j)]
      exact fit i j
    intro i
    have t : target i ∈ s w := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [val _ t]
    exact sub_le_iff_le_add'.mpr (paid i.val i.property (nz i))
  choose z pass cheap using fill
  let r := Replies.ofPages s z pass present
  obtain ⟨w,top⟩ := (H d (Finset.subset_union_left.trans old) r).exists
  apply top
  intro y hy
  let i : ↥tests := ⟨y,hy⟩
  have read : r.price w (Obj.map d.index y.1) = paint (s w) (z w) (target i) := dite_eq_left (nz i)
  exact read.trans_le (sub_nonpos.mp (cheap w i))

end Certified.Kit.LocalSheet.Coupling
end
