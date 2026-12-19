module
public import RH.Supplement.Certificates.SheetLedger

/-! Auxiliary arrays can be entered without a proof of rectangularity.
Sizes and index ranges are types. Every other restriction is checked. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound
namespace ExactPrice.Payments.Sparse

open Issue.Sheet

structure Cell where
  n : ℕ
  m : ℕ
  site : Fin m → Grid
  color : Fin m → Fin n → ℕ
  coeff : Fin n → ℚ

def Cell.make (a : Cell) (ok : ColorLaw a.color) : RawCode :=
  ⟨a.n,a.m,a.site,a.color,a.coeff,ok⟩

def Cell.ofCode (a : RawCode) : Cell := ⟨a.n,a.m,a.site,a.color,a.coeff⟩

inductive Step where
  | one
  | bounds (x : Cell)
  | product (x y : Cell)
  | scalar (x : Cell) (c : ℚ)
  | matrix (x y : Cell) (c : Fin x.n × Fin y.n → ℚ)
  | binary (x : Cell) (z : Fin x.n → ℚ) (m : ℕ) (f : Fin m → Grid)

namespace Step

def parse : Step → Option Computation
  | .one => some .one
  | .bounds x => if h : ColorLaw x.color then some (.bounds (x.make h)) else none
  | .product x y => if h : ColorLaw x.color ∧ ColorLaw y.color then
      some (.product (x.make h.1) (y.make h.2)) else none
  | .scalar x c => if h : ColorLaw x.color then some (.scalar (x.make h) c) else none
  | .matrix x y c => if h : ColorLaw x.color ∧ ColorLaw y.color then
      some (.matrix (x.make h.1) (y.make h.2) c) else none
  | .binary x z m f => if h : ColorLaw x.color then some (.binary (x.make h) z m f) else none

def lower : Computation → Step
  | .one => .one
  | .bounds x => .bounds (.ofCode x)
  | .product x y => .product (.ofCode x) (.ofCode y)
  | .scalar x c => .scalar (.ofCode x) c
  | .matrix x y c => .matrix (.ofCode x) (.ofCode y) c
  | .binary x z m f => .binary (.ofCode x) z m f

theorem roundtrip (d : Computation) : (lower d).parse = some d := by
  cases d <;> simp [lower,parse,Cell.make,Cell.ofCode,RawCode.ok]

end Step

structure Input where
  target : Sheet.Table
  tests : List (ℕ × Step)
  wires : List (Grid × Grid)

def parseStep (x : ℕ × Step) := x.2.parse.map (fun u => (x.1,u))

def Input.read (a : Input) : Option Sheet.Data :=
  (a.tests.mapM parseStep).map fun ys => ⟨a.target,ys,a.wires⟩

def Input.lower (d : Sheet.Data) : Input :=
  ⟨d.target,d.tests.map fun x => (x.1,Step.lower x.2),d.wires⟩

theorem Input.roundtrip (d : Sheet.Data) : (Input.lower d).read = some d := by
  have e (tests : List Sheet.Action) :
      (tests.map fun x => (x.1,Step.lower x.2)).mapM parseStep = some tests := by
    induction tests with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.mapM_cons,ih]
      simp [parseStep, Step.roundtrip]
  rw [Input.read,Input.lower,e]
  rfl

variable (geo : List Request) (qs : List Input)

def submit : Option (GroundInput × List Amount) := do
  let d ← qs.mapM Input.read
  run geo d

theorem succeeds : (submit geo qs).isSome = true ↔
    ∃ d, qs.mapM Input.read = some d ∧
      ∀ a ∈ d, ∃ ok : a.target.Good, ∀ v ∈ a.tests, Sheet.admitted (a.target.job ok) v := by
  unfold submit
  cases x : qs.mapM Input.read with
  | none => simp
  | some d => simp [returns]

theorem report {n : GroundInput} {l : List Amount} (ok : submit geo qs = some (n,l)) :
    Certificate.check n l = true ∧ ∀ a ∈ qs, ∃ b j,
      a.read = some b ∧ Report b j (read (Payments.answer n l)) := by
  obtain ⟨d,h,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes,all⟩ := verified geo d e
  refine ⟨yes,?_⟩
  intro a ha
  obtain ⟨b,m,x⟩ := mapped h ha
  obtain ⟨j,v⟩ := all b m
  exact ⟨b,j,x,v⟩

end ExactPrice.Payments.Sparse
end
