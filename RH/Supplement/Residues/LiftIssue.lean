module
public import RH.Supplement.Residues.LiftGlobal
public import RH.Certificates.Logarithms.Rounding

/-! Prefixes are tested in increasing order. The program has only a finite
work list, a precision and the erased proof that some prefix passes. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

namespace Work
variable (b : Work) (e : Amount)

def result (n : ℕ) := do
  let l ← Certificate.issue (b.g.grow n)
  return (l,Claim.entry (b.g.grow n) l)

def start (d : ℕ) (ready : ∃ n, b.test (Grid.rounding d) n = true) :=
  b.result (b.first (Grid.rounding d) ready)

structure Successful (n : ℕ) (l : List Amount) (x : Reading → Amount) : Prop where
  check : Certificate.check (b.g.grow n) l = true
  answer : x = Claim.entry (b.g.grow n) l
  original : b.original.holds 0 (read (b.H e x))
  groups : b.valid e x

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K} (w : ℚ ≃+* K)

include w in
theorem validity {n : ℕ} {l : List Amount} {x : Reading → Amount} (he : 0 < e.val)
    (yes : b.test e n = true) (hit : b.result n = some (l,x)) :
    b.Successful e n l x := by
  cases h : Certificate.issue (b.g.grow n) with
  | none => simp [result,h] at hit
  | some z =>
    simp [result,h] at hit
    obtain ⟨rfl,rfl⟩ := hit
    have hz := Certificate.verified h
    have val : b.valid e (Claim.entry (b.g.grow n) z) :=
      fun p hp => certified _ _ _ w he (List.all_eq_true.mp yes p hp) hz
    refine ⟨hz,rfl,b.protect_raw _ _ val _ ?_ _ ?_,val⟩
    · exact fun i hi => List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hi))
    · have fit := Certificate.confirmed w hz
      rw [Claim.read_entry w]
      unfold fits at fit
      simp only [Test.rename_ok,sheet,Test.holds,Test.all_ok,Issue.series,requests,
        GroundInput.grow,List.filterMap_append,List.mem_append] at fit
      unfold original
      simp only [Claim.old,sheet,Test.rename_ok,Test.holds,Test.all_ok,Issue.series,requests]
      exact ⟨fun x hx => fit.1 x (.inl hx),fun x hx => fit.2 x (.inl hx)⟩

variable [PrimeBase K]

include w in
theorem produced (seed : Z.Seed) (funded : PanelFunded Z) (d : ℕ)
    (h : ∃ n, b.test (Grid.rounding d) n = true) :
    ∃ l x, b.start d h = some (l,x) ∧
      b.Successful (Grid.rounding d) (b.first (Grid.rounding d) h) l x := by
  let n := b.first (Grid.rounding d) h
  obtain ⟨l,hl⟩ := Certificate.printed w seed funded (b.g.grow n)
  have hh : b.result n = some (l,Claim.entry (b.g.grow n) l) := by simp [result,hl]
  exact ⟨_,_,hh,b.validity _ w (Grid.rounding_spec d).1 (b.first_ok _ h).1 hh⟩

theorem issued (seed : Z.Seed) (funded : PanelFunded Z) (d : ℕ)
    (ok : b.supported w Z) :
    let e := Grid.rounding d
    let h := (b.stops e w (Grid.rounding_spec d).1 ok).exists
    ∃ l x, b.start d h = some (l,x) ∧ b.Successful e (b.first e h) l x :=
  b.produced w seed funded d _

end Work
end ExactPrice.Residue.Room
end
