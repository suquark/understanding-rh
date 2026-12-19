module
public import RH.Certificates.Moves.RawWinData

/-! Number a layout once. Addition of its two coefficient lists
commutes with that numbering. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawWin
open ExactPrice
open scoped Certified.RationalRead.Sparse

variable {K : Subfield ℂ} {X : Type} [Finite X]

theorem sound (w : ℚ ≃+* K) (D : Data) (ok : check D = true) :
    ∃ t, Recipe t ∧ ∀ (δ : ℝ) (p : Obj K Plane → ℝ),
      (win D).holds δ (p ∘ seen w) ↔ t.holds δ p := by
  let L := D.1.layout.map Survey.site
  have loc : sites (support D.1) = L.finite_supp.toFinset := by
    ext x
    simp [sites,support_iff,L,Layout.supp_map]
  have eq : seen w (total D) = ticket L (D.1.tensor w + w ∘ D.2) := by
    change ticket L ((write D.1 (D.1.coeff + D.2)).tensor w) = _
    rw [PrimeRule.write_add]
  unfold check at ok
  rw [RawMove.live_iff w,eq,ticket,Raw.obj_ne] at ok
  refine ⟨_,Recipe.binary L _ _ ok,?_⟩
  intro δ p
  simp only [win,pair_iff,Function.comp_apply,eq,fee_eq,loc]
  rfl

theorem cover (w : ℚ ≃+* K) (L : Layout Plane X) (rat : ∀ i ∈ L.supp, fixed i)
    (T U : X → K) (nz : T+U ≠ 0) :
    ∃ D : Data, check D = true ∧ ∀ (δ : ℝ) (p : Obj K Plane → ℝ),
      (win D).holds δ (p ∘ seen w) ↔
      (pairTest (ticket L (T+U)) (ticket L T) (ticket L U)
        (sharedBit K L.finite_supp.toFinset)).holds δ p := by
  let s := L.finite_supp.toFinset
  have sr : RationalSites s := rat_iff.mpr fun i h => rat i (L.finite_supp.mem_toFinset.mp h)
  have sub : L.supp ⊆ s := fun _ h => L.finite_supp.mem_toFinset.mpr h
  obtain ⟨a⟩ := Copy.exists_rep w L T
  let z := w.symm ∘ U ∘ a.e
  let D : Data := ⟨a.c,z⟩
  have fst : seen w D.1 = ticket L T := a.page.trans (on_grid sr sub T)
  have snd : seen w (write D.1 D.2) = ticket L U :=
    (a.next (z:=z) (V:=U) (fun _ => w.apply_symm_apply _)).trans (on_grid sr sub U)
  have tot : seen w (total D) = ticket L (T+U) := by
    refine (a.next (z:=a.c.coeff + z) (V:=T+U) ?_).trans (on_grid sr sub _)
    intro i
    change w (a.c.coeff i + w.symm (U (a.e i))) = T (a.e i) + U (a.e i)
    rw [map_add,w.apply_symm_apply,a.coord]
  have loc : support D.1 = s.image index := by
    ext i
    simp [support_iff,D,a.lay,Layout.supp_comap,Layout.supp_map,s]
  have pass : check D = true := by
    rw [check,RawMove.live_iff w,tot,ticket,Raw.obj_ne]
    exact nz
  refine ⟨D,pass,?_⟩
  intro δ p
  simp only [win,pair_iff,Function.comp_apply,fst,snd,tot,fee_eq,loc,sites_exact sr]
  rfl

end Certified.RationalRead.RawWin
end
