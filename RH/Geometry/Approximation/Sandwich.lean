module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Hinge
public import RH.Geometry.Approximation.FinSup
import RH.Geometry.Approximation.SphereCover

noncomputable section
open Real Finset Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology RealInnerProductSpace
open BoseMeasure
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Upper offers use only the algebraic price of two lists.
A lower offer for f is the negative of an upper offer for −f. -/
@[expose] public def offers (t : ℝ) (f : PL) : Set ℝ :=
  {q | ∃ l m : List Pair, (∀ p ∈ l, p.b < 0) ∧ (∀ p ∈ m, p.b < 0) ∧
    f + hinges l ≤ hinges m ∧ q = quoteList t m - quoteList t l}

@[expose] public def quote (t : ℝ) (f : PL) : ℝ := sInf (offers t f)

/-- The two ends are paid for by the *same* positive error table. -/
@[expose] public def FiniteHingeBounds (t : ℝ) (f : PL) : Prop :=
   ∀ ε > 0, ∃ u ∈ offers t f, ∃ l ∈ offers t (-f), u + l ≤ ε

private lemma offers_of_tables {t q : ℝ} {p n e f : PL}
    (hp : IsSum p) (hn : IsSum n) (he : Pays t e q)
    (bd : ∀ x, |f x - (p x - n x)| ≤ e x) :
    ∃ u ∈ offers t f, ∃ l ∈ offers t (-f), u + l ≤ 2 * q := by
  obtain ⟨s, hs, rfl⟩ := hp.exists_list
  obtain ⟨l, hl, rfl⟩ := hn.exists_list
  obtain ⟨m, hm, rfl, rfl⟩ := he.toList
  refine ⟨_, ⟨l,s ++ m,hl,fun d h => (List.mem_append.mp h).elim (hs d) (hm d),?_,rfl⟩,
    _,⟨s,l ++ m,hs,fun d h => (List.mem_append.mp h).elim (hl d) (hm d),?_,rfl⟩,?_⟩
  · intro x
    simp only [hinges_append, PL.add_apply]
    linarith only [(abs_le.mp (bd x)).2]
  · intro x
    simp only [hinges_append, PL.add_apply,PL.neg_apply]
    linarith only [(abs_le.mp (bd x)).1]
  · simp only [quoteList_append]
    linarith

/-- Every profile used below vanishes on a neighbourhood of the origin. -/
@[expose] public def Flat (f : PL) : Prop := ∀ᶠ P in 𝓝 0, f P = 0

public lemma Flat.checks {I : Type} [Finite I] {f : PL} (g : I → PL)
    (neg : ∀ i, g i 0 < 0) (h : ∀ P, (∀ i, g i P ≤ 0) → f P = 0) : Flat f := by
  have hs : ∀ᶠ P in 𝓝 0, ∀ i, g i P ≤ 0 :=
    eventually_all.mpr fun i =>
      ((g i).continuous.continuousAt.eventually (gt_mem_nhds (neg i))).mono fun _ e => e.le
  exact hs.mono h

/-- Two offers from one common table of spherical directions. -/
public theorem finite_hinge_bounds {t : ℝ} {f : PL} (hz : Flat f) (ht : 0 < t) :
    FiniteHingeBounds t f := by
  intro ε he
  obtain ⟨p,n,e,c,hp,hn,pay,small,h⟩ :=
    SphereGrid.ready_flat hz ht _ (show 0 < ε/4 by positivity)
  obtain ⟨u,hu,l,hl,q⟩ := offers_of_tables hp hn pay h
  exact ⟨u,hu,l,hl,by linarith only [q,small]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
