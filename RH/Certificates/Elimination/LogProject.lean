module
public import RH.Certificates.Elimination.LogRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A row stands for f(x) ≤ slack * ε.  Keep the coefficient of ε
so that projection applies to all positive tolerances at once. -/
@[expose] public section
namespace ExactPrice
variable {X : Type*}
structure Cut (X : Type*) where
  f : Lin X
  slack : ℚ

namespace Cut

def mono (f : Lin X) : Cut X := ⟨f,1⟩
def minus (a b : Cut X) : Cut X := ⟨a.f.minus b.f,a.slack-b.slack⟩

noncomputable def score (x : X → ℝ) (ε : ℝ) (a : Cut X) : ℝ :=
  a.f.eval x - a.slack * ε

@[simp] theorem score_minus (a b : Cut X) (x : X → ℝ) (ε : ℝ) :
    (a.minus b).score x ε = a.score x ε - b.score x ε := by
  simp only [score,minus,Lin.eval_minus,Rat.cast_sub]
  ring

variable [DecidableEq X]

/-- The endpoint for the eliminated coordinate. -/
def root (i : X) (a : Cut X) : Cut X :=
  ⟨(Lin.var i).minus (a.f.mul (a.f.slope i)⁻¹),-(a.f.slope i)⁻¹ * a.slack⟩

theorem difference (a : Cut X) (i : X) (x : X → ℝ) (ε t : ℝ) :
    a.score (Function.update x i t) ε = a.score x ε + a.f.slope i * (t - x i) := by
  simp only [score,Lin.change]
  ring

theorem at_end (a : Cut X) (i : X) (x : X → ℝ) (ε t : ℝ) (h : a.f.slope i ≠ 0) :
    a.score (Function.update x i t) ε =
      a.f.slope i * (t - (a.root i).score x ε) := by
  have hi : (a.f.slope i:ℝ) ≠ 0 := by exact_mod_cast h
  rw [difference]
  simp only [score,root,Lin.eval_minus,Lin.eval,Rat.cast_mul,Rat.cast_neg,Rat.cast_inv]
  field_simp
  ring

theorem left (a : Cut X) (i : X) (x : X → ℝ) (ε t : ℝ) (h : a.f.slope i < 0) :
    a.score (Function.update x i t) ε ≤ 0 ↔ (a.root i).score x ε ≤ t := by
  rw [at_end _ _ _ _ _ h.ne]
  have h' : (a.f.slope i:ℝ) < 0 := by exact_mod_cast h
  constructor
  · intro ok
    by_contra! bad
    exact (mul_pos_of_neg_of_neg h' (sub_neg.mpr bad)).not_ge ok
  · intro ok
    exact mul_nonpos_of_nonpos_of_nonneg h'.le (sub_nonneg.mpr ok)

theorem right (a : Cut X) (i : X) (x : X → ℝ) (ε t : ℝ) (h : 0 < a.f.slope i) :
    a.score (Function.update x i t) ε ≤ 0 ↔ t ≤ (a.root i).score x ε := by
  rw [at_end _ _ _ _ _ h.ne']
  have h' : (0:ℝ) < a.f.slope i := by exact_mod_cast h
  simpa using mul_le_mul_iff_right₀ h' (b:=t-(a.root i).score x ε) (c:=0)

end Cut

def Fits (rows : List (Cut X)) (ε : ℝ) (x : X → ℝ) : Prop :=
  ∀ a ∈ rows, a.score x ε ≤ 0

variable [DecidableEq X]

def low (i : X) (rows : List (Cut X)) :=
  (rows.filter (fun a => decide (a.f.slope i < 0))).map (Cut.root i)

def high (i : X) (rows : List (Cut X)) :=
  (rows.filter (fun a => decide (0 < a.f.slope i))).map (Cut.root i)

def flat (i : X) (rows : List (Cut X)) :=
  rows.filter (fun a => decide (a.f.slope i = 0))

def project (i : X) (rows : List (Cut X)) := flat i rows ++
  (low i rows).flatMap fun l => (high i rows).map fun h => l.minus h

theorem project_iff (i : X) (rows : List (Cut X)) (x : X → ℝ) (ε : ℝ) :
    Fits (project i rows) ε x ↔ Fits (flat i rows) ε x ∧
      ∀ l ∈ low i rows, ∀ h ∈ high i rows, l.score x ε ≤ h.score x ε := by
  simp only [Fits,project,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
    Cut.score_minus,sub_nonpos]

theorem fits_iff (i : X) (rows : List (Cut X)) (x : X → ℝ) (ε t : ℝ) :
    Fits rows ε (Function.update x i t) ↔
      Fits (flat i rows) ε x ∧
      (∀ l ∈ low i rows, l.score x ε ≤ t) ∧
      (∀ h ∈ high i rows, t ≤ h.score x ε) := by
  simp only [Fits,flat,low,high,List.forall_mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro ok
    refine ⟨?_,?_,?_⟩
    · rintro a ⟨ha,hs⟩
      simpa [Cut.difference,hs] using ok a ha
    · rintro a ⟨ha,hs⟩
      exact (a.left i x ε t hs).mp (ok a ha)
    · rintro a ⟨ha,hs⟩
      exact (a.right i x ε t hs).mp (ok a ha)
  · rintro ⟨f,l,h⟩ a ha
    rcases lt_trichotomy (a.f.slope i) 0 with hn|hz|hp
    · exact (a.left i x ε t hn).mpr (l a ⟨ha,hn⟩)
    · simpa [Cut.difference,hz] using f a ⟨ha,hz⟩
    · exact (a.right i x ε t hp).mpr (h a ⟨ha,hp⟩)

theorem drop (i : X) {rows : List (Cut X)} {x : X → ℝ} {ε : ℝ} (ok : Fits rows ε x) :
    Fits (project i rows) ε (Function.update x i 0) := by
  obtain ⟨f,l,h⟩ := (fits_iff i rows (Function.update x i 0) ε (x i)).mp (by simpa)
  exact (project_iff ..).mpr ⟨f,fun a ha b hb => (l a ha).trans (h b hb)⟩

end ExactPrice
