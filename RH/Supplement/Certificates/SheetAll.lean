module
public import RH.Supplement.Certificates.SheetLevel

/-! Transfer from an integer level to a specified finite task list.
The bound is determined by the operations and pairs of positions
alone. No pricing data or semantic convergence estimate enters it. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound
namespace ExactPrice.Payments.Sparse.Level

open Issue.Sheet Sheet.Round

def codes (d : Sheet.Data) :=
  (d.tests.map fun x => slot x.2) ++ d.wires.map Encodable.encode

def enoughFor (ds : List Sheet.Data) := (ds.flatMap codes).foldr max 0 + 1

theorem below {ds : List Sheet.Data} {d : Sheet.Data} {i k : ℕ} (mem : d ∈ ds)
    (h : i ∈ codes d) (big : enoughFor ds ≤ k) : i < k := by
  have up (l : List ℕ) (m : i ∈ l) : i ≤ l.foldr max 0 := by
    induction l with
    | nil => cases m
    | cons x xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp m with rfl|m
      · exact le_max_left ..
      · exact le_max_of_le_right (ih m)
  exact (Nat.succ_le_succ (up _ (List.mem_flatMap.mpr ⟨_,mem,h⟩))).trans big

variable (geo : List Request) (ds : List Sheet.Data) {k : ℕ}

theorem simultaneous (valid : ∀ a ∈ ds, a.compile.isSome = true)
    (big : enoughFor ds ≤ k) :
    ∃ n l, compute k geo (ds.map Sheet.Data.target) = some (n,l) ∧
      Certificate.check n l = true ∧
      ∀ a ∈ ds, ∃ j, Report a j (read (Payments.answer n l)) := by
  have ok : (compute k geo (ds.map Sheet.Data.target)).isSome = true := by
    apply (returns ..).mpr
    intro t ht
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp ht
    obtain ⟨good,_⟩ := (accepted d).mp (valid d m)
    exact good
  obtain ⟨⟨n,l⟩,e⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨cert,all⟩ := checked _ _ _ e
  refine ⟨n,l,e,cert,?_⟩
  intro a ha
  obtain ⟨j,rep⟩ := all _ (List.mem_map_of_mem ha)
  have same : a.target.read = some j := rep.source
  refine ⟨j,same,rep.primes,rep.mass,rep.balance,rep.lattice,?_,?_⟩
  · exact fun u h => rep.wire_price u
      (below ha (List.mem_append_right _ (List.mem_map_of_mem h)) big)
  intro d h
  obtain ⟨good,fit⟩ := (accepted a).mp (valid a ha)
  rw [Sheet.Table.read,dite_eq_left good] at same
  apply rep.scan d (below ha (List.mem_append_left _ (List.mem_map_of_mem h)) big)
  rw [← Option.some.inj same]
  exact fit d h

end ExactPrice.Payments.Sparse.Level
end
