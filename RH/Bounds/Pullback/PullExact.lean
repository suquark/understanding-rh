module
public import RH.Bounds.Pullback.PullLayout
public import RH.Bounds.Demand.DemandSeats

/-! The completed arrays represent the specified centered views
exactly. Equality here is equality of tensors, independently of any
price inequalities. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

variable {X : Type} [Finite X] (d : Data X)
variable {K : Subfield ℂ} (w : ℚ ≃+* K)

theorem identity {V : View Plane X} (h : Shows d.cols V) :
    RationalRead.seen w (table d).c = Watch.seen V.center (1 : X → K) := by
  have t := table_exact d
  change (Raw.of (table d).physical (w ∘ (table d).c.coeff)).obj =
    (Raw.of V.center.layout (V.center.expand (1:X → K))).obj
  cases isEmpty_or_nonempty X with
  | inl empty =>
    have z : (table d).c.coeff = 0 := by
      ext i
      by_contra nz
      obtain ⟨x,_⟩ := t.support _ nz
      exact isEmptyElim x
    have unit : (1 : X → K) = 0 := funext fun x => isEmptyElim x
    rw [unit,V.center.expand_zero,z,show (w ∘ (0:Fin (table d).c.n → ℚ)) = 0 from funext
      (fun _ => map_zero w)]
    exact (Raw.obj_zero.mpr rfl).trans (Raw.obj_zero.mpr rfl).symm
  | inr nx =>
    obtain ⟨e,he,ht⟩ := represented d h
    refine Raw.obj_eq.mpr (.inl ⟨e,he,?_⟩)
    intro i
    change w ((table d).c.coeff i) = V.center.expand (1:X → K) (e i)
    by_cases u : (table d).c.coeff i = 0
    · have z : e i ∉ Set.range V.center.encode := by
        rintro ⟨x,g⟩
        have eq := e.injective ((ht x).trans g)
        exact one_ne_zero ((t.active x).symm.trans (by rw [eq,u]))
      rw [u,map_zero,View.expand,View.push_of_notMem _ _ z]
    obtain ⟨x,rfl⟩ := t.support _ u
    rw [t.active,map_one,ht,V.separates_center.expand_encode]
    rfl

end ExactPrice.Pullback
end
