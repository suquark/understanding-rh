module
public import RH.Digits.Recovery.Signals.LabelBook
public import Mathlib.Data.Finset.Sort

/-! A product gives all pairs of labels. Joining two observations
appends their columns even if their coordinates coincide. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open ExactSites (Coord point)
variable {X Y A : Type} {V W : View Plane X} {U : View Plane Y}
  {l r : List (Column X)} {u : List (Column Y)}

def block [DecidableEq A] (a : Labels X) (s : List Coord) (f : X → A) :=
  s.map fun p => Column.output a p f

theorem one [DecidableEq A] (a : Labels X) (p : Coord) (f : X → A) :
    Shows [Column.output a p f] (View.copy (point p) f) := by
  intro z x y
  simp only [List.mem_singleton,forall_eq,Column.output_eq,View.rel_copy]
  exact ⟨fun h e => h e.symm,fun h e => h e.symm⟩

def pack : Coord ≃ Lex (ℚ × ℚ) where
  toFun x := toLex (x 0,x 1)
  invFun p := ![(ofLex p).1,(ofLex p).2]
  left_inv x := by funext i;fin_cases i <;> rfl
  right_inv _ := rfl

def ordered (s : Finset Coord) : List Coord :=
  ((s.image pack).sort (· ≤ ·)).map pack.symm

theorem ordered_mem (s : Finset Coord) (p : Coord) : p ∈ ordered s ↔ p ∈ s := by
  simp [ordered]

theorem copies [DecidableEq A] (a : Labels X) (f : X → A)
    (s : List Coord) (t : Finset Plane) (h : ∀ z, (∃ p ∈ s, point p = z) ↔ z ∈ t) :
    Shows (block a s f) (View.copies t f) := by
  intro z x y
  constructor
  · intro hz ht
    obtain ⟨p,hp,e⟩ := (h z).mpr ht
    exact (Column.output_eq ..).mp (hz _ (List.mem_map_of_mem hp) e)
  · intro hz c hc e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact (Column.output_eq ..).mpr (hz ((h z).mp ⟨_,hp,e⟩))

theorem Shows.pull (h : Shows l V) (f : Y → X) :
    Shows (l.map (Column.pull f)) (V.comap f) := by
  intro z x y
  rw [View.rel_comap,← h]
  simp [Column.pull]

theorem Shows.join (h : Shows l V) (k : Shows r W) : Shows (l ++ r) (V ⊔ W) := by
  intro z x y
  rw [List.forall_mem_append,h,k]
  rfl

def Data.prod (a : Data X) (b : Data Y) : Data (X × Y) where
  labels := a.labels.pair b.labels
  cols := a.cols.map (Column.pull Prod.fst) ++ b.cols.map (Column.pull Prod.snd)

def Data.center (d : Data X) : Data X :=
  letI := d.labels.eq
  ⟨d.labels,d.cols ++ [Column.output d.labels 0 id]⟩

theorem Shows.center {d : Data X} (h : Shows d.cols V) : Shows d.center.cols V.center := by
  let := d.labels.eq
  have hu := one d.labels 0 id
  rw [ExactSites.point_zero] at hu
  exact h.join hu

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
