module
public import RH.Prices.WireGrid.First.ShiftPrepare
public import RH.Prices.WireGrid.First.ShiftRealize

/-! Choose the table before the lower-price comparison. The point names and
the strict geometric separation are needed only at the time of selection. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open WireTicket Flow

structure Placed [Fintype ι] {n : ℕ} (X : ι → Plane) (lam : ℚ) (R : Chart ι I n)
    (f : I → Plane) (z : Slots ι n → Plane) : Prop where
  actual : ∀ j i x, f (R.site (j,x) i) = X x + z i + z j
  quote : ∀ x y, dist (f x) (f y) + lam ≤ (R.wire x y:ℝ)
  positive : 0 < R.L
  opposite : ∀ e, f (R.left e) = -f (R.right e) ∧ 0 < ‖f (R.right e)‖
  gap : (R.L:ℝ)+1 < ∑ e, dist (f (R.left e)) (f (R.right e))

theorem select (Q : Finset (Obj K Plane × ℚ)) (S : Finset Plane)
    {lam : ℚ} (hl : 0 < lam)
    (live : ∀ z ∈ realFees Q, z.1 ≠ 0)
    (bad : ¬ Compatible (basic (allowedKit K)) (realFees Q)) :
    ∃ d : Sites (1 : Obj K Plane), S ⊆ d.P ∧
      (∀ z ∈ Q, z.1.supp ⊆ d.P) ∧
      ∃ (b : Test K d.SlotOf) (n : ℕ) (J : Type) (_ : Fintype J)
        (R : Chart d.SlotOf J n) (f : J → Plane) (z : Slots d.SlotOf n → Plane),
        Placed d.X lam R f z ∧ R.Refuses b (shifted d.index Q) ∧
        Cert (lhs b.list) (rhs b.list) := by
  obtain ⟨d,inc,supp,b,θ,γ,ht,hg,prev,refuse⟩ := prepare Q S live bad
  obtain ⟨n,J,inst,R,f,z,hit,site,wire,top,pos,ends,room⟩ := realize_diameter d.X hl ht hg
  exact ⟨d,inc,supp,b,n,J,inst,R,f,z,⟨site,wire,pos,ends,room⟩,refuse R hit top,prev⟩

end FiniteStock.Shifts
end
