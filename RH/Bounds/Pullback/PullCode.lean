module
public import RH.Bounds.Pullback.PullPair

/-! A data set is a finite list of columns, each with a rational
coordinate and one letter per original label. Adding the label at
zero makes the occupied rows distinct. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open Offset.Columns
variable {X Y : Type} (d : Data X)
def read (i : Fin d.cols.length) (x : X) := ((d.cols.get i).letter x).val
def positionList (i : Fin d.cols.length) := (d.cols.get i).grid

def code : Array X :=
  ⟨RawMove.relocate (cell d.labels (read d) 1) (positionList d),position d.labels (read d)⟩

def Agree (s : Grid) (x y : X) :=
  ∀ c ∈ d.cols, c.grid = s → c.letter x = c.letter y

theorem code_like (s : Grid) (x y : X) :
    (code d).like s x y ↔ Agree d s x y := by
  change (∀ i, positionList d i = s →
    dye d.labels (read d) i (position d.labels (read d) x) =
    dye d.labels (read d) i (position d.labels (read d) y)) ↔ _
  simp only [color]
  constructor
  · intro h c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact fun g => Fin.ext (h i g)
  · intro h i g
    exact congrArg Fin.val (h _ (d.cols.get_mem i) g)

theorem origin {x y : X} (e : (code d.center).like 0 x y) : x = y := by
  let _ := d.labels.eq
  have h := (code_like d.center 0 x y).mp e
  exact (Column.output_eq d.labels 0 id x y).mp
    (h (Column.output d.labels 0 id) (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))) rfl)

theorem exact_at_origin (o : ∀ {x y}, (code d).like 0 x y → x = y) : (code d).Exact := by
  let _ := d.labels.census
  let f := position d.labels (read d)
  have inj : Function.Injective f := by
    intro x y e
    apply o
    exact fun i _ => congrArg ((code d).c.color i) e
  refine ⟨fun g => o g,?_,?_⟩
  · intro x
    change ((coeff d.labels (read d) 1 (f x) : ℤ) : ℚ) = 1
    rw [as_push, View.push_injective _ inj]
    simp
  · intro i h
    change ((coeff d.labels (read d) 1 i : ℤ) : ℚ) ≠ 0 at h
    rw [as_push] at h
    obtain ⟨x,p,_⟩ := View.push_apply_ne_zero (f:=f) (T:=1) (y:=i) (by exact_mod_cast h)
    exact ⟨x,p⟩

def pull (ys : Labels Y) (f : Y → X) : Data Y := ⟨ys,d.cols.map (Column.pull f)⟩
def join (e : Data X) : Data X := ⟨d.labels,d.cols ++ e.cols⟩

theorem off_zero {s : Grid} (nz : s ≠ 0) (x y : X) :
    (code d.center).like s x y ↔ Agree d s x y := by
  rw [code_like]
  let _ := d.labels.eq
  simp only [Agree, Data.center, List.forall_mem_append, List.mem_singleton, forall_eq]
  simp [Column.output, nz.symm]

theorem pull_copies (ys : Labels Y) (f : Y → X) :
    (code d.center).Copies (code (pull d ys f).center) f := by
  intro s hn x y
  rw [off_zero d hn,off_zero _ hn]
  rintro h c e
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
  exact h _ ha

theorem join_copies (e : Data X) :
    ((code d.center).pair (code e.center)).Copies
      (code (join d e).center) (fun x => (x,x)) := by
  intro s hn x y
  rw [Array.pair_like,off_zero d hn,off_zero e hn,off_zero _ hn]
  simp only [Agree,join,List.forall_mem_append,imp_self]

end ExactPrice.Pullback
end
