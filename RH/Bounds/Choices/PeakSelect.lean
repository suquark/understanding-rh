module
public import RH.Bounds.Stage.StageResult

/-! Compare a finite list of lines at a given table. Ties preserve the earlier
line. The procedure uses exact comparisons of rational powers. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

namespace Peak

variable (x : Reading → Amount)

def scan (f : Line) : List Line → Line
  | [] => f
  | g :: rows => scan (if Amount.le (g.calcAt x) (f.calcAt x) then f else g) rows

def Highest (rows : List Line) (f : Line) : Prop :=
  f ∈ rows ∧ ∀ g ∈ rows, g.eval (read x) ≤ f.eval (read x)

theorem scan_ok (f : Line) (rows : List Line) :
    Highest x (f :: rows) (scan x f rows) := by
  induction rows generalizing f with
  | nil => simp [scan,Highest]
  | cons g tail ih =>
    let v := if Amount.le (g.calcAt x) (f.calcAt x) then f else g
    obtain ⟨mem,ge⟩ := ih v
    have bound := ge v (List.mem_cons_self ..)
    have h : v ∈ [f,g] ∧ f.eval (read x) ≤ v.eval (read x) ∧
        g.eval (read x) ≤ v.eval (read x) := by
      have step : Amount.le (g.calcAt x) (f.calcAt x) = true ↔
          g.eval (read x) ≤ f.eval (read x) := by
        rw [Amount.le_iff,Lin.correct,Lin.correct]
        rfl
      unfold v
      split
      · rename_i e
        exact ⟨by simp,le_rfl,step.mp e⟩
      · rename_i e
        exact ⟨by simp,le_of_not_ge (fun a => e (step.mpr a)),le_rfl⟩
    change Highest x (f :: g :: tail) (scan x v tail)
    constructor
    · rcases List.mem_cons.mp mem with yes | yes
      · rw [yes]
        have mv := h.1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mv ⊢
        exact mv.imp_right Or.inl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ yes)
    · intro w mw
      simp only [List.mem_cons] at mw
      rcases mw with rfl | rfl | e
      · exact h.2.1.trans bound
      · exact h.2.2.trans bound
      · exact ge w (List.mem_cons_of_mem _ e)

inductive Verdict where
  | empty
  | low (f : Line)
  | high (f : Line)
  | inside (f : Line)

def classify (a b : Line) : List Line → Verdict
  | [] => .empty
  | f :: rows =>
    let v := scan x f rows
    if Amount.le ((up v).calcAt x) (a.calcAt x) then .low v
    else if Amount.le ((up b).calcAt x) (v.calcAt x) then .high v
    else .inside v

def Result (P : Plan) (rows : List Line) : Verdict → Prop
  | .empty => rows = []
  | .low f => Highest x rows f ∧ ∀ g ∈ rows,
      g.eval (read x) + 4 * slack.val ≤ P.left.eval (read x)
  | .high f => Highest x rows f ∧ P.right.eval (read x) + 4 * slack.val ≤ f.eval (read x)
  | .inside f => Highest x rows f ∧ P.within x f = true

theorem result (P : Plan) (rows : List Line) :
    Result x P rows (classify x P.left P.right rows) := by
  cases rows with
  | nil => rfl
  | cons f rows =>
    have max := scan_ok x f rows
    rw [classify]
    split
    · rename_i e
      rw [Amount.le_iff,Lin.correct,Lin.correct,up_ok] at e
      exact ⟨max,fun g hg => (add_le_add_left (max.2 g hg) _).trans e⟩
    · rename_i l
      split
      · rename_i e
        rw [Amount.le_iff,Lin.correct,Lin.correct,up_ok] at e
        exact ⟨max,e⟩
      · rename_i h
        exact ⟨max,by simp [Plan.within,Bool.eq_false_iff.mpr l,Bool.eq_false_iff.mpr h]⟩

def report (P : Plan) (k B N : ℕ) : Option (List Amount × Verdict) := do
  let l ← Certificate.issue (prefixAt N)
  let x := Claim.entry (prefixAt N) l
  return (l,classify x P.left P.right (P.rows k B))

end Peak
end ExactPrice.Temperatures
end
