module
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.Splitting.PadProgram

/-! Each row of an instruction specifies a single integer x. A step
visits the integers g from 0 to L-1 in order. It copies g at all left
sites and x-g at all right sites. The next instruction reads these
extended labels in the same order. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
open DigitLabels ExactSites
open OAI.NumberTheory.Transcendence.Tensor (Plane)

structure Instruction where
  scale : ℚ
  left : Finset Coord
  right : Finset Coord
  values : List ℤ

namespace Instruction

def size (p : Instruction) := length p.scale (bound p.values)
variable {E : Type}

def read (p : Instruction) (xs : Labels E) (e : E) : ℤ :=
  letI := xs.eq
  p.values[xs.all.idxOf e]?.getD 0

def write (a : ℚ) (left right : Finset Coord) (xs : Labels E) (x : E → ℤ) : Instruction :=
  ⟨a,left,right,xs.all.map x⟩

theorem read_write (a : ℚ) (left right : Finset Coord) (xs : Labels E)
    (x : E → ℤ) (e : E) :
    (write a left right xs x).read xs e = x e := by
  let := xs.eq
  have h := List.idxOf_lt_length_of_mem (xs.cover e)
  change ((xs.all.map x)[xs.all.idxOf e]?).getD 0 = _
  rw [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_idxOf h]
  rfl

def output (p : Instruction) (d : Data E) : Data (E × Fin p.size) :=
  let labels := d.labels.pair (Labels.fin p.size)
  let y := fun z : E × Fin p.size => p.read d.labels z.1 - (z.2.val:ℤ)
  ⟨labels,d.cols.map (Column.pull Prod.fst) ++
    (block labels (ordered p.left) Prod.snd ++ block labels (ordered p.right) y)⟩

end Instruction

structure Frame (X : Type) where
  E : Type
  old : E → X
  data : Data E

namespace Frame
variable {X Y Z : Type}

def start (d : Data X) : Frame X := ⟨X,id,d⟩

def next (s : Frame X) (p : Instruction) : Frame X :=
  ⟨s.E × Fin p.size,s.old ∘ Prod.fst,p.output s.data⟩

def run (s : Frame X) (steps : List Instruction) := steps.foldl next s

theorem append (s : Frame X) (u v : List Instruction) :
    s.run (u ++ v) = (s.run u).run v := List.foldl_append

/-- The isomorphism compares two finite label types. It does not enter
the program. The first equality keeps the projection to the initial label. -/
def Presents (s : Frame X) (f : Y → X) (V : View Plane Y) :=
  ∃ u : Y ≃ s.E, (∀ y, s.old (u y) = f y) ∧
    Shows (s.data.cols.map (Column.pull u)) V

theorem initial {d : Data X} {V : View Plane X} (h : Shows d.cols V) :
    (start d).Presents id V := by
  refine ⟨Equiv.refl X,fun _ => rfl,?_⟩
  exact h.pull id

theorem visible {s : Frame X} {f : Y → X} {V : View Plane Y}
    (h : s.Presents f V) : DigitLabels.Printed V := by
  obtain ⟨u,_,shown⟩ := h
  exact ⟨⟨s.data.labels.change u.symm,_⟩,shown⟩

end Frame
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
