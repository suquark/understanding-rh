module
public import RH.Prices.WireGrid.First.ShiftPanel
import Mathlib.Tactic.Linarith

/-! Only the translated source letters and binary wires occur in the words.
The product of long wires is a target, not an additional free letter. -/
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

abbrev Letter (I : Type) (Q : Finset (Obj K ι × ℚ)) (n : ℕ) :=
  (↥Q × Slots ι n × Slots ι n) ⊕ (I × I)

def tensor (R : Chart ι I n) (Q : Finset (Obj K ι × ℚ)) : Letter I Q n → Obj K I :=
  Sum.elim (fun z => Obj.map (R.cell z.2.1 z.2.2) z.1.val.1)
    (fun xy => (Raw.edge K xy.1 xy.2 (Fin 2)).obj)

def cost (R : Chart ι I n) (Q : Finset (Obj K ι × ℚ)) : Letter I Q n → ℝ :=
  Sum.elim (fun z => (z.1.val.2:ℝ)) (fun xy => (R.wire xy.1 xy.2:ℝ))

variable {R : Chart ι I n} {Q : Finset (Obj K ι × ℚ)} {b : Test K ι}

lemma spokes [Nonempty I] (R : Chart ι I n) (Q : Finset (Obj K ι × ℚ)) :
    Spokes (R.tensor Q) := by
  obtain ⟨x⟩ := ‹Nonempty I›
  refine ⟨x,fun i => ⟨[.inr (i,x)],?_⟩⟩
  rw [List.map_singleton,List.prod_singleton]
  exact Obj.Res.refl _

theorem menu [Fintype I] [Nonempty I] (reject : R.Refuses b Q)
    (previous : Cert (lhs b.list) (rhs b.list)) (nonnegative : ∀ q ∈ Q, 0 ≤ q.2) :
    ∃ h : ℕ, 0 < h ∧ ∃ W : Menu K I, Cert ((Menu.single (net K R.ends) (net_ne K _))^h) W ∧
      ∀ y ∈ W, y ≠ 0 ∧ ∃ w : List (Letter I Q n), (w.map (R.tensor Q)).prod = y ∧
        (w.map (R.cost Q)).sum < (h:ℝ)*R.L := by
  have nn (i : Letter I Q n) : 0 ≤ R.cost Q i := by
    rcases i with ⟨q,j,k⟩|⟨x,y⟩
    · exact Rat.cast_nonneg.mpr (nonnegative q.val q.property)
    exact Rat.cast_nonneg.mpr (R.pos x y)
  refine wire_menu (R.tensor Q) (R.cost Q) nn (R.spokes Q) (net_ne K R.ends) R.L ?_
  intro A paid high
  exact refuse reject previous A (fun q hq j i => paid (.inl (⟨q,hq⟩,j,i)))
    (fun x y => paid (.inr (x,y))) high

end Chart
end FiniteStock.Shifts
end
