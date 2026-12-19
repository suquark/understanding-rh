module
public import RH.Coefficients.Bose.TapPL
public import RH.Coefficients.Phase.Basic

/-! Finite inequalities for localized polynomial signals on the real plane. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Bose Set

variable {R L X : Type} [CommRing R] {T : Bose R L X} {p i : ℕ}
    {G : ℝ} {x y : Signal R L X} {A B : Set Plane}

/-- A single certified profile, at height G or above throughout A. -/
def On (T : Bose R L X) (p i : ℕ) (G : ℝ) (A : Set Plane) (x : Signal R L X) : Prop :=
  ∃ f, T.Tag p i x f ∧ ∀ t ∈ A, G ≤ f t

theorem On.const (h : T.Tag p i x (.const G)) : On T p i G A x :=
  ⟨_, h, fun _ _ => le_rfl⟩

theorem On.mono (h : On T p i G A x) (hAB : B ⊆ A) : On T p i G B x := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun z hz => h z (hAB hz)⟩

theorem On.add (hx : On T p i G A x) (hy : On T p i G A y) : On T p i G A (x+y) := by
  obtain ⟨f, hf, u⟩ := hx
  obtain ⟨g, hg, v⟩ := hy
  exact ⟨_, hf.add hg, fun z hz => le_min (u z hz) (v z hz)⟩

theorem On.neg (h : On T p i G A x) : On T p i G A (-x) := by
  obtain ⟨f, hf, u⟩ := h
  exact ⟨f, hf.neg, u⟩

theorem On.smul (h : On T p i G A x) (r : R) : On T p i G A (r • x) := by
  obtain ⟨f, hf, u⟩ := h
  exact ⟨f, hf.smul r, u⟩

theorem On.sum {ι : Type*} {z : ι → Signal R L X} {s : Finset ι}
    (h : ∀ j ∈ s, On T p i G A (z j)) : On T p i G A (∑ j ∈ s, z j) :=
  Finset.sum_induction _ (fun a => On T p i G A a) (fun _ _ => On.add) (On.const Tag.zero) h

theorem On.union (h : On T p i G A x) (k : On T p i G B x) :
    On T p i G (A ∪ B) x := by
  obtain ⟨f, hf, u⟩ := h
  obtain ⟨g, hg, v⟩ := k
  refine ⟨_, hf.sup hg, ?_⟩
  rintro z (hz | hz)
  · exact le_max_of_le_left (u z hz)
  · exact le_max_of_le_right (v z hz)

theorem On.full (h : On T p i G univ x) : T.Tag p i x (.const G) := by
  obtain ⟨_, hf, v⟩ := h
  exact hf.mono fun z => v z trivial

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
