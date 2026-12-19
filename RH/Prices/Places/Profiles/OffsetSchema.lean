module
public import RH.Prices.Places.Columns.OffsetWords
public import RH.Coefficients.Sectors.Defs

/-! For each copy, one read for each old label column and each degree coordinate. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Graded DigitLabels
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace SectorSchema

variable {K L X I : Type} {n : ℕ} {d : Deg X I}
abbrev Entry (L : Type) (n : ℕ) (d : Deg X I) := (Fin n → L) × Word n d

structure Inputs (L X I : Type) (n : ℕ) (d : Deg X I) where
  data : Data L
  rows : Labels X
  taps : Labels I

def inputs (a : Data L) (r : Labels X) (b : Labels I) (n : ℕ) (d : Deg X I) :=
  Inputs.mk (n:=n) (d:=d) a r b

def coef (a : L → Deg X I → ℤ) (x : Entry L n d) : ℤ := ∏ j, a (x.1 j) (x.2 j)

namespace Inputs
variable (S : Inputs L X I n d)

def labels : Labels (Entry L n d) :=
  (S.data.labels.vec n).pair (wordLabels S.rows S.taps d n)

abbrev Pos (L X I : Type) (n : ℕ) := Fin n × (Column L ⊕ X ⊕ I)

def tags : List (Pos L X I n) :=
  (List.finRange n) ×ˢ (S.data.cols.map Sum.inl ++
    S.rows.all.map (Sum.inr ∘ Sum.inl) ++ S.taps.all.map (Sum.inr ∘ Sum.inr))

def size := S.tags.length

def value (p : Pos L X I n) (x : Entry L n d) : ℕ :=
  match p.2 with
  | .inl c => (c.letter (x.1 p.1)).val
  | .inr (.inl k) => (x.2 p.1).1 k
  | .inr (.inr j) => (x.2 p.1).2 j

def read (i : Fin S.size) := fun x : Entry L n d => value (S.tags.get i) x

noncomputable def site (A : Graded K L X I) (p : Pos L X I n) : Plane :=
  match p.2 with
  | .inl c => ExactSites.point c.grid
  | .inr (.inl k) => A.row k
  | .inr (.inr j) => A.tap j

noncomputable def u (A : Graded K L X I) (i : Fin S.size) := site A (S.tags.get i)

theorem shows [Finite X] [Finite I] (A : Graded K L X I) (h : Shows S.data.cols A.label.center) :
    ∀ y x x', (∀ i, S.u A i = y → S.read i x = S.read i x') ↔
      (A.sectorView n d).rel y x x' := by
  intro y x x'
  change _ ↔ (∀ j, A.label.center.rel y (x.1 j) (x'.1 j)) ∧
    (∀ j, A.degreeView.rel y (x.2 j) (x'.2 j))
  constructor
  · intro H
    have onList (p : Pos L X I n) (mem : p ∈ S.tags) (eq : site A p = y) :
        value p x = value p x' := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact H i eq
    constructor
    · intro j
      apply (h ..).mp
      intro c hc eq
      exact Fin.ext (onList (j,.inl c) (List.mem_product.mpr ⟨List.mem_finRange _,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc))⟩) eq)
    · intro j
      rw [Graded.degreeView_rel]
      exact ⟨fun k eq => onList (j,.inr (.inl k)) (List.mem_product.mpr ⟨List.mem_finRange _,
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨k,S.rows.cover k,rfl⟩))⟩) eq.symm,
        fun k eq => onList (j,.inr (.inr k)) (List.mem_product.mpr ⟨List.mem_finRange _,
          List.mem_append_right _ (List.mem_map.mpr ⟨k,S.taps.cover k,rfl⟩)⟩) eq.symm⟩
  · rintro ⟨H,D⟩ i
    unfold u read
    have mem := S.tags.get_mem i
    generalize S.tags.get i = p at mem ⊢
    obtain ⟨j,r⟩ := p
    have hr := (List.mem_product.mp mem).2
    have row := (A.degreeView_rel y (x.2 j) (x'.2 j)).mp (D j)
    rcases List.mem_append.mp hr with hc | ht
    · rcases List.mem_append.mp hc with hv | hk
      · obtain ⟨c,cm,rfl⟩ := List.mem_map.mp hv
        exact fun eq => congrArg Fin.val ((h ..).mpr (H j) c cm eq)
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hk
        exact fun eq => row.1 k eq.symm
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
      exact fun eq => row.2 k eq.symm

end Inputs
end SectorSchema
