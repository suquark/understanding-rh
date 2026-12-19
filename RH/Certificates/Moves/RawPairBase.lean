module
public import RH.Certificates.Moves.RawMove

/-! Enumerate the support before applying either placement. This retains
coordinates identified by one placement but distinguished by the other. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawMove
variable {A X : Type} {K : Subfield ℂ} (w : ℚ ≃+* K) [Finite X]

theorem packet (L : Layout A X) (T : X → K) (f : A → Plane)
    (hf : ∀ i ∈ L.supp, fixed (f i)) :
    ∃ (c : RawCode) (s : Fin c.m → A), (∀ i, Survey.site (c.site i) = f (s i)) ∧
      ∀ (h : A → Plane) (u : Fin c.m → Grid), (∀ i, Survey.site (u i) = h (s i)) →
        seen w (relocate c u) = Obj.map h (Raw.of L T).obj := by
  classical
  let := L.finite_supp.fintype
  let e := (Finite.equivFin X).symm
  let g := (Finite.equivFin L.supp).symm
  let s (i : Fin (Nat.card L.supp)) := (g i).val
  obtain ⟨a,_,rel⟩ := RawCode.colors (L.comap e)
  have ok : ColorLaw (a ∘ s) := by
    constructor
    · intro i j eq
      apply (L.comap e).separate
      intro k
      by_cases hk : k ∈ L.supp
      · have r := (rel (s (g.symm ⟨k,hk⟩)) i j).mp (eq _)
        simpa only [s,Equiv.apply_symm_apply] using r
      exact L.rel_of_notMem hk _ _
    · intro i u
      let v (k : A) := if hk : k ∈ L.supp then u (g.symm ⟨k,hk⟩) else i
      obtain ⟨j,hj⟩ := (L.comap e).glue i v
      refine ⟨j,fun k => (rel (s k) _ _).mpr ?_⟩
      have eq : v (s k) = u k := by
        unfold v
        rw [dite_eq_left (show s k ∈ L.supp from (g k).property)]
        exact congrArg u (g.symm_apply_apply k)
      rw [← eq]
      exact hj (s k)
  let c : RawCode := ⟨_,_,fun i => index (f (s i)),a ∘ s,w.symm ∘ T ∘ e,ok⟩
  refine ⟨c,s,fun i => hf _ (g i).property,?_⟩
  intro h u hu
  rw [relocate_eq]
  refine Raw.obj_eq.mpr (.inl ⟨e,?_,fun i => w.apply_symm_apply (T (e i))⟩)
  intro p i j same k hk
  by_cases mem : k ∈ L.supp
  · let r := g.symm ⟨k,mem⟩
    have er : s r = k := by simp only [s,r,Equiv.apply_symm_apply]
    have eq : Survey.site (u r) = p := by rw [hu,er,hk]
    have hh := (rel (s r) i j).mp (same r eq)
    rw [er] at hh
    exact hh
  exact L.rel_of_notMem mem _ _

end Certified.RationalRead.RawMove
end
