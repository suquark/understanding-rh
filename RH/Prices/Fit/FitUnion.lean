module
public import RH.Geometry.Reflection.Pages.CopyRestriction
public import RH.Prices.Fit.FitFace
public import RH.Tensor.Edges.Realize

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

namespace Unify
open SquareCopy
variable [DecidableEq S]

abbrev letter (K : Type) [Field K] (s : Finset S) (A : Type) [Finite A] :=
  (Raw.label K (Subtype.val : ↥s → S) A).obj

set_option maxHeartbeats 650000 in
lemma join {s t : Finset S} (h : (s ∩ t).Nonempty)
    {A : Type} [Finite A] [Nonempty A] [DecidableEq A] {m k p e : ℕ} [Fact p.Prime]
    (v : A ↪ Word k m)
    (hn : (Fintype.card ↥(s ∩ t) + Fintype.card ↥t)*m < p^(e+1)) (hp : (p:K) ≠ 0) :
    let I := Ticket ↥(s ∩ t) ↥t k m (p^(e+1))
    (letter K s A * letter K t I).Res (letter K (s ∪ t) A * letter K (s ∩ t) A) := by
  intro I
  let l : ↥(s ∩ t) → S := Subtype.val
  let r : t → S := Subtype.val
  have := h.to_subtype
  obtain ⟨w,mem⟩ := h
  let z : s := ⟨w,(Finset.mem_inter.mp mem).1⟩
  let x (j : s → A) := j z
  let L := Layout.shared (Subtype.val : s → S) A
  have localRead (i : ↥(s ∩ t)) (j u : s → A) (hj : shared s A K j ≠ 0)
      (hu : shared s A K u ≠ 0) (eq : L.rel (l i) j u) : x j = x u := by
    have q : ∀ f g, j f = j g := by by_contra h; exact hj (ite_eq_right h)
    have w : ∀ f g, u f = u g := by by_contra h; exact hu (ite_eq_right h)
    let y : s := ⟨_,(Finset.mem_inter.mp i.property).1⟩
    exact (q z y).trans ((eq y rfl).trans (w y z))
  have src : Set.range (Sum.elim l r) ⊆ Set.range r := by
    rintro _ ⟨(i | q),rfl⟩
    · exact ⟨⟨_,(Finset.mem_inter.mp i.property).2⟩,rfl⟩
    exact ⟨q,rfl⟩
  let U (j : (s → A) × (t → A)) : K := if ∀ i, j.2 i = x j.1 then shared s A K j.1 else 0
  let u := s ∪ t
  let f (i : s) : u := ⟨_,Finset.mem_union_left _ i.property⟩
  let y (i : t) : u := ⟨_,Finset.mem_union_right _ i.property⟩
  let g (j : u → A) := ((fun i => j (f i)),fun i => j (y i))
  have recover : (Raw.of (L.prod (Layout.shared r A)) U).obj.Res (letter K u A) := by
    apply Obj.res_obj.mpr
    have eq : shared u A K = fun j => U (g j) := by
      funext j
      have cover (i : u) : (∃ d, i = y d) ∨ ∃ d, i = f d :=
        (Finset.mem_union.mp i.property).symm.imp (fun h => ⟨⟨_,h⟩,rfl⟩) (fun h => ⟨⟨_,h⟩,rfl⟩)
      simp only [U,g,shared,x,← ite_and]
      split <;> split <;> try rfl
      · rename_i h ne
        exact (ne ⟨fun _ => h _ _,fun _ _ => h _ _⟩).elim
      · rename_i ne e
        obtain ⟨h₁,h₂⟩ := e
        refine (ne ?_).elim
        have all (i : u) : j i = j (f z) := by
          rcases cover i with ⟨d,rfl⟩|⟨d,rfl⟩
          · exact h₁ d
          · exact h₂ d z
        exact fun i l => (all i).trans (all l).symm
    change (L.prod (Layout.shared r A)).Res U (Layout.shared (Subtype.val : u → S) A) (shared u A K)
    rw [eq]
    exact Layout.res_pull _ (fun _ _ _ h => ⟨fun i => h (f i),fun j => h (y j)⟩)
  have paid : (letter K s A * (Raw.label K (Sum.elim l r) I).obj).Res
      ((Raw.of (L.prod (Layout.shared r A)) U).obj * (Raw.label K l A).obj) :=
    Obj.res_obj.mpr (transfer_raw v hn hp L (shared s A K) x l r localRead)
  exact ((Obj.Res.refl _).mul (Raw.label_drop K src)).trans
    (paid.trans (recover.mul (Obj.Res.refl _)))

end Unify
end ShortFit
end
