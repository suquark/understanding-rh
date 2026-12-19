module
public import RH.Supplement.Certificates.SheetCharge
public import RH.Supplement.Certificates.SheetPrefix

/-! Read the local prices in increasing prime order. The target,
all local computations and all wires use the same certificate. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound
namespace ExactPrice.Payments.Sparse

open Issue.Sheet

theorem mapped {A B : Type} {f : A → Option B} {a : List A} {b : List B}
    (ok : a.mapM f = some b) {y : A} (h : y ∈ a) :
    ∃ z ∈ b, f y = some z := by
  induction a generalizing b with
  | nil => cases h
  | cons i is ih =>
    cases m : f i with
    | none => simp [List.mapM_cons,m] at ok
    | some x =>
      cases n : is.mapM f with
      | none => simp [List.mapM_cons,m,n] at ok
      | some xs =>
        simp only [List.mapM_cons,m,n] at ok
        cases ok
        rcases List.mem_cons.mp h with rfl|s
        · exact ⟨_,List.mem_cons_self,m⟩
        obtain ⟨_,h₁,h₂⟩ := ih n s
        exact ⟨_,List.mem_cons_of_mem _ h₁,h₂⟩

structure Report (a : Sheet.Data) (j : RationalRead.Job) (r : Reading → ℝ) : Prop where
  source : a.target.read = some j
  primes : ∀ p : Nat.Primes, p ∈ j.primes ↔ p.val ∈ a.target.primes
  mass : squareMass j.cell = ∑ i, (a.target.value i).natAbs ^ 2
  balance : 0 ≤ (∑ p, (P j r p j.cell - H r j.cell)) +
    Real.log (∑ i, (a.target.value i).natAbs ^ 2 : ℕ) / 2
  lattice : ∀ p, let k := exponent j p * Real.log p.val.val
    k ≤ P j r p j.cell ∧ P j r p j.cell ≤ H r j.cell + k
  lines : ∀ e ∈ a.wires, ∀ p, P j r p (wire e) = H r (wire e)
  terms : ∀ d ∈ a.tests, ∃ p : ↥j.primes, p.val.val = d.1 ∧
    Law d.1 (H r) (P j r p) d.2

theorem read_back {a : Sheet.Data} {b : Issue.Panel} {r : Reading → ℝ}
    (eq : a.compile = some b) (ok : Balanced b r) :
    Report a b.target r := by
  obtain ⟨job,hj,next⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨l,hl,fin⟩ := Option.bind_eq_some_iff.mp next
  cases fin
  obtain ⟨primes,mass⟩ := a.target.exact hj
  refine ⟨hj,primes,mass,?_,ok.bounds,ok.wires,?_⟩
  · rw [← mass]
    exact ok.target
  intro d hd
  obtain ⟨z,mem,h⟩ := mapped hl hd
  obtain ⟨site,op⟩ := command h
  refine ⟨z.v,site,law _ _ _ op ?_⟩
  rw [← site]
  exact ok.tests z mem

theorem all {data : List Sheet.Data} {bs : List Issue.Panel} {r : Reading → ℝ}
    (ok : Sheet.compile data = some bs) (h : ∀ b ∈ bs, Balanced b r) :
    ∀ a ∈ data, ∃ j, Report a j r := by
  intro a ha
  obtain ⟨b,hb,e⟩ := mapped ok ha
  exact ⟨_,read_back e (h b hb)⟩

end ExactPrice.Payments.Sparse
end
