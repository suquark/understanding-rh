module
public import RH.Digits.Recovery.Geometry.ExactSites
public import RH.Digits.Labels.Read
public import Mathlib.Data.ZMod.Basic

/-! Use an explicit list to number outputs by their first occurrence.
The list may have repeated labels. No comparison of real points is needed. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open ExactSites (Coord point)
variable {X Y A : Type}

structure Labels (X : Type) where
  all : List X
  cover : ∀ x, x ∈ all
  eq : DecidableEq X

namespace Labels

@[instance_reducible] def census (a : Labels X) : Fintype X :=
  letI := a.eq
  Fintype.ofList a.all a.cover

def pair (a : Labels X) (b : Labels Y) : Labels (X × Y) where
  all := a.all.product b.all
  cover x := List.mem_product.mpr ⟨a.cover x.1,b.cover x.2⟩
  eq := letI := a.eq; letI := b.eq; inferInstance

def fin (n : ℕ) : Labels (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, inferInstance⟩

def modular (n : ℕ) [NeZero n] : Labels (ZMod n) where
  all := (List.range n).map Nat.cast
  cover x := List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩
  eq := inferInstance

def vectors (a : Labels X) : (n : ℕ) → List (Fin n → X)
  | 0 => [Fin.elim0]
  | n+1 => a.all.flatMap fun h => (vectors a n).map fun t => Fin.cons h t

theorem vectors_cover (a : Labels X) {n : ℕ} (x : Fin n → X) : x ∈ a.vectors n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨_,a.cover (x 0),List.mem_map.mpr ⟨_,ih (fun i => x i.succ),?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def vec (a : Labels X) (n : ℕ) : Labels (Fin n → X) where
  all := a.vectors n
  cover := a.vectors_cover
  eq := letI := a.eq; inferInstance

def change (a : Labels X) (f : X ≃ Y) : Labels Y where
  all := a.all.map f
  cover y := List.mem_map.mpr ⟨_, a.cover (f.symm y), f.apply_symm_apply y⟩
  eq := letI := a.eq; fun y z => decidable_of_iff _ (f.symm.injective.eq_iff (a := y) (b := z))

end Labels

structure Column (X : Type) where
  grid : Coord
  radix : ℕ
  letter : X → Fin radix

namespace Column

def index [DecidableEq A] (l : List A) (x : A) (h : x ∈ l) : Fin l.length :=
  ⟨l.idxOf x,List.idxOf_lt_length_of_mem h⟩

lemma at_index [DecidableEq A] (l : List A) (x : A) (h : x ∈ l) :
    l.get (index l x h) = x := List.getElem_idxOf _

def output [DecidableEq A] (a : Labels X) (u : Coord) (f : X → A) : Column X where
  grid := u
  radix := (a.all.map f).length
  letter x := index _ _ (List.mem_map_of_mem (a.cover x))

theorem output_eq [DecidableEq A] (a : Labels X) (u : Coord) (f : X → A) (x y : X) :
    (output a u f).letter x = (output a u f).letter y ↔ f x = f y := by
  constructor
  · intro h
    exact (at_index _ _ (List.mem_map_of_mem (a.cover x))).symm.trans
      ((congrArg (a.all.map f).get h).trans (at_index _ _ (List.mem_map_of_mem (a.cover y))))
  · intro h
    exact Fin.ext (congrArg (a.all.map f).idxOf h)

def pull (f : Y → X) (c : Column X) : Column Y := ⟨c.grid,c.radix,c.letter ∘ f⟩

end Column

def Shows (l : List (Column X)) (V : View Plane X) : Prop :=
  ∀ z x y, (∀ c ∈ l, point c.grid = z → c.letter x = c.letter y) ↔ V.rel z x y

structure Data (X : Type) where
  labels : Labels X
  cols : List (Column X)

def Printed (V : View Plane X) : Prop := ∃ d : Data X, Shows d.cols V

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
