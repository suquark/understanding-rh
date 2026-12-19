module
public import RH.Bounds.Demand.DemandHolds
public import RH.Bounds.Demand.DemandRate

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Table G)
include rows

open SquareCopy OAI.NumberTheory.ExtendedRiemannHypothesis.GridReveal
variable {A X : Type} [Finite X] [Finite A] [Nonempty A] [DecidableEq A]

theorem reveal_on {P Q : Type} [Fintype P] [Nonempty P] [Fintype Q]
    (L : Layout Plane X) (T : X → K) (x : X → A) (a : P → Plane) (b : Q → Plane)
    (nz : T ≠ 0)
    (hx : ∀ i : P, ∀ j l, T j ≠ 0 → T l ≠ 0 → L.rel (a i) j l → x j = x l)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, p (attached L T x b).obj * log 2 ≤ p (Raw.of L T).obj * log 2 +
      (Flat.width (Finset.univ.image (Sum.elim a b)) - Flat.width (Finset.univ.image a)) *
      log (Nat.card A) + δ := by
  refine increment rows.toProducts L T x a b nz hx (Width.nonnegative _) ?_ ?_ pos
  · intro I _ _ η h
    exact (rows.label (Sum.elim a b) I h).mono fun _ e => sub_le_iff_le_add'.mp (abs_le.mp e).2
  · intro _ h
    exact (rows.label a A h).mono fun _ e => (abs_le.mp e).1

theorem reveal (L : Layout Plane X) (T : X → K) (x : X → A) (s t : Finset Plane)
    (hs : s.Nonempty) (nz : T ≠ 0)
    (hx : ∀ i ∈ s, ∀ j l, T j ≠ 0 → T l ≠ 0 → L.rel i j l → x j = x l)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G,
      p (attached L T x (Subtype.val : ↥t → Plane)).obj * log 2 ≤
        p (Raw.of L T).obj * log 2 + (Flat.width (s ∪ t) - Flat.width s) * log (Nat.card A) + δ := by
  have : Nonempty ↥s := hs.to_subtype
  let a : ↥s → Plane := Subtype.val
  let b : ↥t → Plane := Subtype.val
  have sites : Finset.univ.image (Sum.elim a b) = s ∪ t := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact .inl i.property
      · exact .inr i.property
    · rintro (h|h)
      · exact ⟨.inl ⟨_,h⟩,rfl⟩
      · exact ⟨.inr ⟨_,h⟩,rfl⟩
  have base : Finset.univ.image a = s := by ext; simp [a]
  have h := reveal_on rows L T x a b nz (fun i => hx _ i.property) pos
  rw [sites,base] at h
  exact h

end Certified.Watch.Direct
end
