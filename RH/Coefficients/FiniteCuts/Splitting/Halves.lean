module
public import RH.Coefficients.FiniteCuts.Elimination.Interval

/-! A cut used repeatedly at one fixed positive margin.
The sides are selected independently on different inputs. They obey linear
relations at every tag, by subtraction on the two strict half-planes. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
open Transfer
variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
    {p a b : ℕ} {A : Set Plane}

def left (d : Cut) := {z : Plane | ⟪d.u,z⟫ < d.b}
def right (d : Cut) := {z : Plane | d.b < ⟪d.u,z⟫}

/-- Only a sum and the two complementary local bounds will be needed. -/
structure Halves (T : Bose R L X) (p m : ℕ) (G : ℝ) (d : Cut)
    (x u v : Signal R L X) : Prop where
  sum : u+v=x
  lo : On T p m G (left d)ᶜ u
  hi : On T p m G (right d)ᶜ v

variable {m : ℕ} {G : ℝ} {d : Cut} {u v u' v' : Signal R L X}

theorem On.lower (h : On T p m G A x) (ha : a ≤ m) : On T p a G A x := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf.lower ha,h⟩

theorem Halves.add (h : Halves T p m G d x u v) (k : Halves T p m G d y u' v') :
    Halves T p m G d (x+y) (u+u') (v+v') :=
  ⟨by rw [← h.sum,← k.sum]; abel,h.lo.add k.lo,h.hi.add k.hi⟩

theorem Halves.smul (h : Halves T p m G d x u v) (c : R) :
    Halves T p m G d (c • x) (c • u) (c • v) :=
  ⟨by rw [← smul_add,h.sum],h.lo.smul c,h.hi.smul c⟩

theorem Halves.combination {I : Type} [Fintype I] {x u v : I → Signal R L X}
    (h : ∀ i, Halves T p m G d (x i) (u i) (v i)) (c : I → R) :
    Halves T p m G d (∑ i, c i • x i) (∑ i, c i • u i) (∑ i, c i • v i) :=
  ⟨by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => ((h i).smul (c i)).sum,
    .sum fun i _ => ((h i).smul (c i)).lo, .sum fun i _ => ((h i).smul (c i)).hi⟩

theorem Halves.pass (h : Halves T p m G d x u v) (ha : a ≤ m)
    (good : On T p a G A x) : On T p a G A u ∧ On T p a G A v := by
  have du : Disjoint (left d) (right d) := disjoint_left.mpr fun z h k => (show ⟪d.u,z⟫ < d.b from h).not_ge (show d.b < ⟪d.u,z⟫ from k).le
  have l := h.lo.lower ha
  have r := h.hi.lower ha
  constructor
  · have z := (good.mono (inter_subset_left (t := (right d)ᶜ))).add
      (r.neg.mono inter_subset_right)
    rw [← h.sum,add_neg_cancel_right] at z
    apply (z.union l).mono
    intro t ht
    by_cases hl : t ∈ left d
    · exact Or.inl ⟨ht,disjoint_left.mp du hl⟩
    · exact Or.inr hl
  · have z := (good.mono (inter_subset_left (t := (left d)ᶜ))).add
      (l.neg.mono inter_subset_right)
    rw [← h.sum,add_comm u v,add_neg_cancel_right] at z
    apply (z.union r).mono
    intro t ht
    by_cases hr : t ∈ right d
    · exact Or.inl ⟨ht,disjoint_left.mp du.symm hr⟩
    · exact Or.inr hr

theorem Halves.rename {Y : Type} {U : Bose R L Y} {i : X → Y}
    (h : Halves T p m G d x u v) (hi : T.Embeds U i) :
    Halves U p m G d (Signal.rename i x) (Signal.rename i u) (Signal.rename i v) :=
  ⟨by rw [← map_add,h.sum],h.lo.rename hi,h.hi.rename hi⟩

/-- Install just one wall. The sum is an exact polynomial identity. -/
theorem bisect (tx : T.Taps x 0) (p m : ℕ) (d : Cut) (hg : 0 < G)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ (Y : Type) (V : Bose R L Y) (j : X → Y) (u v : Signal R L Y),
      T.Path V j ε ∧ V.Taps u 0 ∧ V.Taps v 0 ∧
      Halves V p m G d (Signal.rename j x) u v := by
  let C : Finset Cut := {d}
  let i : C := ⟨d,Finset.mem_singleton_self _⟩
  have : Nonempty C := ⟨i⟩
  obtain ⟨W, -, cost⟩ := WallMask.priced (C:=C) hg hp
  obtain ⟨Y,V,j,f,path,h⟩ := install W tx cost
  have split := from_resolution h le_rfl
  let pred : Region C → Prop := fun s => i ∉ s.val
  let l := Finset.univ.filter pred
  let r := Finset.univ.filter (fun s => ¬ pred s)
  refine ⟨Y,V,j,∑ s ∈ l, f s,∑ s ∈ r, f s,path,
    Taps.sum fun s _ => (split.loc s).center,
    Taps.sum fun s _ => (split.loc s).center,?_,?_,?_⟩
  · exact (Finset.sum_filter_add_sum_filter_not _ pred f).trans split.total
  · apply On.sum
    intro s hs
    have hn : i ∉ s.val := (Finset.mem_filter.mp hs).2
    apply (split.loc s).outside.mono
    intro z hz hc
    have q := hc i
    simp only [hn, ↓reduceIte] at q
    exact hz q
  · apply On.sum
    intro s hs
    have hn : i ∈ s.val := not_not.mp (Finset.mem_filter.mp hs).2
    apply (split.loc s).outside.mono
    intro z hz hc
    have q := hc i
    simp only [hn, ↓reduceIte] at q
    exact hz q


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
