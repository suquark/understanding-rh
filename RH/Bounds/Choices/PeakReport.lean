module
public import RH.Bounds.Choices.PeakSelect

/-! Each table gives a result, including when the list is empty.
The two implications below use the two price estimates separately. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

namespace Peak

variable (P : Plan) (k B N : ℕ)

def Separated : Prop := ∀ g l f, P.within (Claim.entry g l) f = false

theorem actual {l : List Amount} {d : Verdict} (h : report P k B N = some (l,d)) :
    Certificate.check (prefixAt N) l = true ∧
      Result (Claim.entry (prefixAt N) l) P (P.rows k B) d := by
  cases e : Certificate.issue (prefixAt N) with
  | none => simp [report,e] at h
  | some a =>
    simp [report,e] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Certificate.verified e,result ..⟩

theorem split_result (apart : Separated P) (l : List Amount) (v : Verdict)
    (h : report P k B N = some (l,v)) :
    let x := Claim.entry (prefixAt N) l
    let rows := P.rows k B
    (v = .empty ∧ rows = []) ∨
    (∃ f, v = .low f ∧ Highest x rows f ∧ ∀ g ∈ rows,
      g.eval (read x) + 4 * slack.val ≤ P.left.eval (read x)) ∨
    ∃ f, v = .high f ∧ Highest x rows f ∧ P.right.eval (read x) + 4 * slack.val ≤
      f.eval (read x) := by
  have ok := (actual P k B N h).2
  cases v with
  | empty => exact Or.inl ⟨rfl,ok⟩
  | low f => exact Or.inr (Or.inl ⟨f,rfl,ok⟩)
  | high f => exact Or.inr (Or.inr ⟨f,rfl,ok⟩)
  | inside f =>
    exact (Bool.false_ne_true ((apart _ _ _).symm.trans ok.2)).elim

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (Z : Kit K)

include w in
theorem total [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) :
    ∃ l v, report P k B N = some (l,v) := by
  obtain ⟨l,h⟩ := Certificate.printed w seed funded (prefixAt N)
  exact ⟨l,classify (Claim.entry (prefixAt N) l) P.left P.right (P.rows k B),by simp [report,h]⟩

include w in
theorem reaches [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z)
    (apart : Separated P)
    (ok : exclude (leftFail P.left (P.rows k B)) (prefixAt N) = true) :
    ∃ l f, report P k B N = some (l,.high f) := by
  obtain ⟨l,v,e⟩ := total P k B N w Z seed funded
  have lo := (exclude_iff w _ _).mp ok _ (Certificate.confirmed w (actual P k B N e).1)
  rw [holdsAt,Test.rename_ok,left_ok] at lo
  obtain ⟨g,mem,ge⟩ := lo
  rcases split_result P k B N apart l v e with ⟨_,emp⟩ | ⟨f,_,_,miss⟩ | ⟨f,rfl,_⟩
  · exact (List.ne_nil_of_mem mem emp).elim
  · have below := miss g mem
    rw [Claim.read_entry w] at below
    exact (not_le_of_gt ge below).elim
  · exact ⟨l,f,e⟩

end Peak
end ExactPrice.Temperatures
end
