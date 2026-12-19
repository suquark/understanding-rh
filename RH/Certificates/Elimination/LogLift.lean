module
public import RH.Certificates.Elimination.LogProject
import Mathlib.Tactic.Linarith

/-! Recover the eliminated variable. First take the minimum of zero and
the upper bounds. Then increase this value to meet all the lower bounds.
Every increase respects every upper bound by the projected inequalities. -/
@[expose] public section
namespace ExactPrice

namespace Amount

def smaller (a b : Amount) := if a.le b then a else b
def larger (a b : Amount) := if a.le b then b else a
def middle (l h : List Amount) : Amount := l.foldr larger (h.foldr smaller zero)

theorem val_smaller (a b : Amount) : (a.smaller b).val = min a.val b.val := by
  simp only [smaller,le_iff]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

theorem val_larger (a b : Amount) : (a.larger b).val = max a.val b.val := by
  simp only [larger,le_iff]
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (le_of_not_ge ‹_›)).symm

theorem left (l h : List Amount) : ∀ a ∈ l, a.val ≤ (middle l h).val := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    intro a ha
    rw [show middle (y::ys) h = y.larger (middle ys h) from rfl, val_larger]
    rcases List.mem_cons.mp ha with rfl|mem
    · exact le_max_left ..
    · exact (ih a mem).trans (le_max_right ..)

theorem right (l h : List Amount) (b : Amount) (hb : b ∈ h) (ok : ∀ a ∈ l, a.val ≤ b.val) :
    (middle l h).val ≤ b.val := by
  induction l with
  | nil =>
    change (h.foldr smaller zero).val ≤ b.val
    clear ok
    induction h with
    | nil => simp at hb
    | cons z zs ih =>
      rw [List.foldr_cons,val_smaller]
      rcases List.mem_cons.mp hb with rfl|mem
      · exact min_le_left ..
      · exact (min_le_right ..).trans (ih mem)
  | cons y ys ih =>
    rw [show middle (y::ys) h = y.larger (middle ys h) from rfl, val_larger]
    exact max_le (ok y List.mem_cons_self) (ih fun a ha => ok a (List.mem_cons_of_mem _ ha))

end Amount

variable {X : Type*}

noncomputable def read (u : X → Amount) (i : X) := (u i).val

def number (u : X → Amount) (a : Cut X) := a.f.calcAt u

theorem number_val (u : X → Amount) (a : Cut X) :
    (number u a).val = a.score (read u) 0 := by
  simp [number,Lin.correct,Cut.score]
  rfl

def check (rows : List (Cut X)) (u : X → Amount) :=
  rows.all fun a => (number u a).le .zero

@[simp] theorem check_iff (rows : List (Cut X)) (u : X → Amount) :
    check rows u = true ↔ Fits rows 0 (read u) := by
  simp [check,Fits,number_val]

variable [DecidableEq X]

def restore (i : X) (rows : List (Cut X)) (u : X → Amount) : X → Amount :=
  Function.update u i (Amount.middle ((low i rows).map (number u)) ((high i rows).map (number u)))

theorem read_update (i : X) (u : X → Amount) (a : Amount) :
    read (Function.update u i a) = Function.update (read u) i a.val := by
  funext j
  by_cases h : j = i
  · subst j; simp [read]
  · simp [read,h]

theorem restore_ok (i : X) (rows : List (Cut X)) (u : X → Amount)
    (ok : Fits (project i rows) 0 (read u)) : Fits rows 0 (read (restore i rows u)) := by
  obtain ⟨f,bounds⟩ := (project_iff ..).mp ok
  unfold restore
  rw [read_update,fits_iff]
  refine ⟨f,fun a ha => ?_,fun b hb => ?_⟩
  · rw [← number_val]
    exact Amount.left _ _ _ (List.mem_map_of_mem ha)
  · rw [← number_val]
    apply Amount.right _ _ _ (List.mem_map_of_mem hb)
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    rw [number_val,number_val]
    exact bounds _ ha _ hb

end ExactPrice
