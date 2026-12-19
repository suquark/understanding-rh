module
public import RH.Coefficients.FiniteCuts.Elimination.Combine
public import RH.Coefficients.FiniteCuts.Products.Compose

/-! Finite proofs about ordinary sets in the zero-margin fibre. A Bound
includes a simultaneous polyhedral description for positive margins. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

def height (t : Base) := 3 * t.2 / 4 + t.1

structure Bound {R L X : Type} [CommRing R] (T : Bose R L X) (p a : ℕ)
    (x : Signal R L X) (A : LimitSet) : Prop where
  tap : T.Taps x 0
  make : ∃ m : Model A, ∀ t : Base, 0 < t.1 → 0 < t.2 →
    Can T (checkAt x p a (height t) (sectionAt m.P t)ᶜ)

variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
    {p a b : ℕ} {A B C D : LimitSet}

theorem Bound.product (ax : Bound T p (a+b) x A) (ay : Bound T p (a+b) y B)
    (lx : Bound T p a x C) (ly : Bound T p b y D) :
    Bound T p (a+b) (x*y) (prodSet A B C D) := by
  refine ⟨?_,?_⟩
  · simpa using! Taps.mul (s:=0) (a:=0) (b:=0) ax.tap ay.tap
  obtain ⟨m,h⟩ := ax.make
  obtain ⟨n,k⟩ := ay.make
  obtain ⟨u,f⟩ := lx.make
  obtain ⟨v,g⟩ := ly.make
  obtain ⟨r,z,reg⟩ := assemble m n u v
  refine ⟨z,fun t he ht => ?_⟩
  obtain ⟨A',B',C',D',eq⟩ := reg t
  rw [← eq]
  apply Can.product (r t) he (by unfold height; linarith) ax.tap ay.tap
  · rw [A']; exact h t he ht
  · rw [B']; exact k t he ht
  · rw [C']; exact f t he ht
  · rw [D']; exact g t he ht

theorem Bound.add (ax : Bound T p a x A) (ay : Bound T p a y B) :
    Bound T p a (x+y) (fun t => A t ∪ B t) := by
  obtain ⟨m,h⟩ := ax.make
  obtain ⟨n,k⟩ := ay.make
  have eq : ∀ t, sectionAt (fun q => m.P q ∨ n.P q) (0,t) = A t ∪ B t := by
    intro t
    rw [← m.exactAt t,← n.exactAt t]
    rfl
  refine ⟨ax.tap.add ay.tap,⟨_,m.poly.either n.poly,eq⟩, fun t he ht => ?_⟩
  apply ((h t he ht).both (k t he ht)).map
  intro Y U i ok
  change On U p a (height t) (sectionAt m.P t ∪ sectionAt n.P t)ᶜ (Signal.rename i (x+y))
  rw [map_add,compl_union]
  exact (On.mono ok.1 inter_subset_left).add (On.mono ok.2 inter_subset_right)

theorem Bound.meet (ax : Bound T p a x A) (bx : Bound T p a x B) :
    Bound T p a x (fun t => A t ∩ B t) := by
  obtain ⟨m,h⟩ := ax.make
  obtain ⟨n,k⟩ := bx.make
  have eq : ∀ t, sectionAt (fun q => m.P q ∧ n.P q) (0,t) = A t ∩ B t := by
    intro t
    rw [← m.exactAt t,← n.exactAt t]
    rfl
  refine ⟨ax.tap,⟨_,m.poly.both n.poly,eq⟩, fun t he ht => ?_⟩
  apply ((h t he ht).both (k t he ht)).map
  intro Y U i ok
  change On U p a (height t) (sectionAt m.P t ∩ sectionAt n.P t)ᶜ (Signal.rename i x)
  rw [compl_inter]
  exact On.union ok.1 ok.2

theorem Bound.neg (ax : Bound T p a x A) : Bound T p a (-x) A := by
  obtain ⟨m,h⟩ := ax.make
  refine ⟨ax.tap.neg,m, fun t he ht => ?_⟩
  apply (h t he ht).map
  intro Y U i ok
  change On U p a (height t) (sectionAt m.P t)ᶜ (Signal.rename i (-x))
  rw [map_neg]
  exact On.neg ok


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
