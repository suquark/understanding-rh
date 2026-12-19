module
public import RH.Certificates.Logarithms.IssueStage

/-! Each input number publishes a target, a target and wire, or a
target and local rule. Compute all numbers needed by a finite list.
The expanded stage is only needed for a cofinality proof. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Issue.Sheet

variable (b : Issue.Panel)

def item (q : RationalRead.Query b.target) : Input :=
  ⟨b.target,some (.inr q)⟩

def line (e : Grid × Grid) : Input := ⟨b.target,some (.inl e)⟩

def rows : List Input :=
  ⟨b.target,none⟩ :: (b.wires.map (line b) ++ b.localRules.map (item b))

def limit : List Input → ℕ
  | [] => 0
  | i :: rest => max (Encodable.encode i + 1) (limit rest)

def stage (bs : List Issue.Panel) := limit (bs.flatMap rows)

theorem included {xs : List Input} {n : ℕ} (hn : limit xs ≤ n)
    {i : Input} (hi : i ∈ xs) : printOne i ∈ panelsThrough n := by
  apply printed
  induction xs with
  | nil => cases hi
  | cons a xs ih =>
    rw [limit,max_le_iff] at hn
    rcases List.mem_cons.mp hi with rfl|h
    · exact hn.1
    · exact ih hn.2 h

variable {r : Reading → ℝ} {δ : ℝ}

theorem paid (h : ∀ i ∈ rows b, (printOne i).test.holds δ r) :
    b.test.holds δ r := by
  rw [Issue.Panel.test,ExactPrice.Test.holds,ExactPrice.Test.holds,
    ExactPrice.Test.all_ok,ExactPrice.Test.all_ok]
  refine ⟨(h _ List.mem_cons_self).1,?_,?_⟩
  · intro e he
    have fee := h (line b e) (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem he)))
    exact (ExactPrice.Test.all_ok ..).mp fee.2.1 e List.mem_cons_self
  intro q hq
  have fee := h (item b q) (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_map_of_mem hq)))
  exact (ExactPrice.Test.all_ok ..).mp fee.2.2 q List.mem_cons_self

theorem issued {bs : List Issue.Panel} {n : ℕ} (hn : stage bs ≤ n)
    (h : (series (panelsThrough n)).holds δ r) (mem : b ∈ bs) :
    b.test.holds δ r := by
  apply paid
  exact fun _ hi => (ExactPrice.Test.all_ok ..).mp h _
    (included hn (List.mem_flatMap.mpr ⟨b,mem,hi⟩))

end ExactPrice.Issue.Sheet
end
