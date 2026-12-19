module
public import RH.Digits.Corrections.Expansion.Run
public import RH.Bounds.PrimePowers.Transfer.Local

/-! Every row used by a finite clock calculation occurs in a sufficiently large list. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Filter
variable {E : Type}

section
variable {V : View Plane E} {C L R : Type} [Fintype C] [DecidableEq C] [CommRing R]
    {hold : C → (E → R) → Prop} {walls : C → Cell} {letters : L → E → R}

omit [DecidableEq C] in
lemma listSplit {x : E → R} {xs : C → E → R} (h : IsSplit hold x xs) (walls : C → Cell)
    (ok : ∀ i z, hold i z → V.center.HoldsOn (walls i) z) :
    ∀ᶠ S in rowLists V R, IsSplit (fun i z => hold i z ∧ Listed S (walls i) z) x xs := by
  filter_upwards [eventually_all.mpr fun i => listCell (walls i) (xs i) (ok i _ (h.held i))] with S hS
  exact ⟨h.sum_eq,fun i => ⟨h.held i, hS i⟩⟩

lemma listRun {e : Expr C L} {x y : C → E → R}
    (h : Run hold letters e x y) (walls : C → Cell)
    (ok : ∀ i z, hold i z → V.center.HoldsOn (walls i) z) :
    ∀ᶠ S in rowLists V R, Run (fun i z => hold i z ∧ Listed S (walls i) z) letters e x y := by
  induction h with
  | diag => exact .of_forall fun _ => .diag ..
  | block h => exact (listSplit h walls ok).mono fun _ hs => .block hs
  | add _ _ h g => exact (h.and g).mono fun _ h => .add h.1 h.2
  | mul _ _ h g => exact (h.and g).mono fun _ h => .mul h.1 h.2

lemma listTrace {e : Expr C L} {x z : E → R} {ends : Finset C}
    (h : Trace hold letters x e ends z) (walls : C → Cell)
    (ok : ∀ i z, hold i z → V.center.HoldsOn (walls i) z) :
    ∀ᶠ S in rowLists V R, Trace (fun i z => hold i z ∧ Listed S (walls i) z) letters x e ends z := by
  obtain ⟨u,v,hu,hv,hz⟩ := h
  filter_upwards [listSplit hu walls ok, listRun hv walls ok] with S a b
  exact ⟨u,v,a,b,hz⟩
end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
