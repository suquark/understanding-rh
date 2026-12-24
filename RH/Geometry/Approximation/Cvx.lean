module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Basic

/-!
# Convex decomposition and recession

Every PL function is a difference of convex PL functions (finite maxima of affine
pairs), hence also a finite minimum of convex PL functions. A positively homogeneous
`f` admits such decompositions with all functions positively homogeneous; to see this we
define recession (`f` at infinity) by replacing each pair by its linear part.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}

lemma cvx_zero : Cvx 0 := Pair.pl_zero ▸ (0 : Pair).cvx

lemma Cvx.sup (hf : f.Cvx) (hg : g.Cvx) : (f ⊔ g).Cvx := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨t, ht, rfl⟩ := hg
  exact ⟨s ∪ t, hs.mono Finset.subset_union_left, (Finset.sup'_union hs ht _).symm⟩

lemma cvx_sup'_pl {s : Finset Pair} (hs : s.Nonempty) :
    (s.sup' hs Pair.pl).Cvx := ⟨_, _, rfl⟩

/-- Generate convex PL by taking max of pairs. -/
@[elab_as_elim]
lemma Cvx.induction {motive : ∀ f : PL, f.Cvx → Prop} (hf : f.Cvx)
    (pair : ∀ p : Pair, motive p.pl p.cvx)
    (sup : ∀ f g hf hg, motive f hf → motive g hg → motive (f ⊔ g) (hf.sup hg)) :
    motive f hf := by
  obtain ⟨s, hs, rfl⟩ := hf
  have : ∃ h, motive (s.sup' hs Pair.pl) h := by
    apply Finset.sup'_induction hs _ (p := fun f => ∃ h, motive f h)
    · rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩
      exact ⟨_, sup f g hf hg hf' hg'⟩
    · exact fun i _ => ⟨_, pair i⟩
  exact this.choose_spec

lemma Cvx.add (hf : f.Cvx) (hg : g.Cvx) : (f + g).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    induction hg using Cvx.induction with
    | pair q => rw [← Pair.pl_add]; exact Pair.cvx _
    | sup _ _ _ _ h k => rw [add_sup]; exact h.sup k
  | sup _ _ _ _ h k => rw [sup_add]; exact h.sup k

lemma Cvx.sub_pair (hf : f.Cvx) (p : Pair) : (f - p.pl).Cvx := by
  rw [sub_eq_add_neg, ← Pair.pl_neg]
  exact hf.add (Pair.cvx _)

/-- Add a convex function to make `f` convex. -/
lemma exists_cvx_add (f : PL) : ∃ g : PL, g.Cvx ∧ (f + g).Cvx := by
  have join {f g u v : PL} (hu : u.Cvx) (hv : v.Cvx) (hf : (f + u).Cvx) (hg : (g + v).Cvx) :
      ((f ⊔ g) + (u + v)).Cvx := by
    rw [sup_add, ← add_assoc f, add_comm u v, ← add_assoc g]
    exact (hf.add hv).sup (hg.add hu)
  induction f using PL.induction with
  | pair p => exact ⟨0, cvx_zero, by simpa using p.cvx⟩
  | sup _ _ h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    exact ⟨u + v, hu.add hv, join hu hv hf hg⟩
  | inf f g h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    refine ⟨(f ⊔ g) + (u + v), join hu hv hf hg, ?_⟩
    rw [← add_assoc, inf_add_sup, add_add_add_comm]
    exact hf.add hg

lemma exists_cvx_sub (f : PL) : ∃ g h : PL, g.Cvx ∧ h.Cvx ∧ f = g - h := by
  obtain ⟨g,hg,hf⟩ := f.exists_cvx_add
  exact ⟨_, _, hf, hg, (add_sub_cancel_right ..).symm⟩

/-- Finite minimum of convex functions. -/
lemma exists_inf'_cvx (f : PL) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨g,h,hg,hh,rfl⟩ := f.exists_cvx_sub
  obtain ⟨s,hs,rfl⟩ := hh
  refine ⟨s.image (fun p => g - p.pl), hs.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg.sub_pair p
  · rw [Finset.inf'_image, Function.id_comp]
    apply le_antisymm
    · refine Finset.le_inf' _ _ (fun p hp => sub_le_sub_left ?_ _)
      exact Finset.le_sup' _ hp
    · rw [le_sub_comm, Finset.sup'_le_iff]
      intro p hp
      rw [le_sub_comm]
      exact Finset.inf'_le (fun p => g - p.pl) hp

/-- Induction by convex generators and min. -/
@[elab_as_elim]
lemma inf_induction {motive : PL → Prop} (f : PL)
    (base : ∀ f : PL, f.Cvx → motive f)
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  obtain ⟨s, hs, h, rfl⟩ := f.exists_inf'_cvx
  exact Finset.inf'_induction _ _ (fun _ h _ k => inf _ _ h k) (fun _ hi => base _ (h _ hi))

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
