module
public import RH.Supplement.Residues.LiftBatch

/-! All primes use the original ground answer. The final global column
is the maximum of the original value and the demands of these primes.
No request arriving after this operation can change another answer. -/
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
variable (b : Work) (e : Amount) (x : Reading → Amount)

def quote (p : Nat.Primes) := offer b.labels (b.joint p) e x

def finish : List Nat.Primes → Reading → Amount
  | [] => x
  | p :: l => raise (b.quote e x p) (finish l)

def H := b.finish e x b.sites

def valid : Prop := ∀ p ∈ b.sites,
    binding b.labels (b.joint p) e x (b.quote e x p)

theorem dominates (l : List Nat.Primes) {p : Nat.Primes} (hp : p ∈ l)
    (a : Lift p.val) : (b.quote e x p a).val ≤ read (b.finish e x l) (.inl a.code) := by
  induction l with
  | nil => contradiction
  | cons q l ih =>
    rcases List.mem_cons.mp hp with rfl|m
    · exact all_lifts _ _ _
    · exact (ih m).trans (keeps _ _ _)

theorem frozen (ok : b.valid e x) (i : Reading) (hi : Issue.raw i ∈ b.labels) :
    read (b.H e x) i = read x i := by
  have a (l : List Nat.Primes) (hl : l ⊆ b.sites) : read (b.finish e x l) i = read x i := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      have sub : l ⊆ b.sites := fun _ h => hl (List.mem_cons_of_mem q h)
      have cap : capped b.labels (b.finish e x l) (b.quote e x q) := by
        intro a ma
        apply ((ok q (hl List.mem_cons_self)).2.1 _ (List.mem_append_left _ ma)).trans
        change read x _ ≤ read (b.finish e x l) _
        have up (k : List Nat.Primes) (j : Reading) : read x j ≤ read (b.finish e x k) j := by
          induction k with
          | nil => exact le_rfl
          | cons _ _ h => exact h.trans (keeps _ _ _)
        exact up _ _
      exact (unchanged_on cap _ hi).trans (ih sub)
  exact a _ (List.Subset.refl _)

theorem protect_raw (ok : b.valid e x) (t : Test Reading)
    (h : ∀ i ∈ t.vars, Issue.raw i ∈ b.labels) (δ : ℝ)
    (sat : t.holds δ (read x)) : t.holds δ (read (b.H e x)) :=
  (t.congr _ fun i hi => (b.frozen _ _ ok i (h _ hi)).symm).mp sat

theorem all_at (ok : b.valid e x) {p : Nat.Primes} (hp : p ∈ b.sites) :
    Complete b.labels (b.joint p) e x (b.quote e x p) (b.H e x) := by
  refine ⟨(ok p hp).1,rename_ok _ (ok p hp).1,absent _, b.frozen e x ok, b.dominates e x b.sites hp,
    ((b.joint p).congr _ ?_).mp (ok p hp).2.2⟩
  rintro (i|a) hi
  · have mem : Issue.raw i ∈ b.labels :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem (f:=source) hi⟩)
    exact (b.frozen e x ok i mem).symm
  · rfl

theorem individual (ok : b.valid e x) {p : Nat.Primes} {t : Request p.val}
    (h : (⟨p,t⟩ : Order) ∈ b.jobs) :
    t.holds e.val (Sum.elim (read (b.H e x)) (read (b.quote e x p))) :=
  (Test.all_ok ..).mp (b.all_at e x ok (b.listed p t h)).laws t ((contains b p t).mpr h)

end Work
end ExactPrice.Residue.Room
end
