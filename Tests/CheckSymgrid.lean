import RH.Digits.Fans.BinaryChoicePass
import RH.Digits.Fans.BinaryComputeSeed
import RH.Digits.Splitting.BinaryMaskCost

namespace UniformDigits.BinaryCompute.Seed
open Finset
-- Match the ring operations used by BinaryComputeSeed before field imports.
attribute [-instance] ZMod.instField
variable {v : Params} {n : ℕ} (s : Seed v n)

def a (l : Fin n) := s.b l - s.u l

theorem initial (l : Fin n) : s.u l + s.a l = s.b l := by
  simp [a]

theorem a_eq (l : Fin n) : s.a l =
    ∑ i : Rank v, if high v false i then 0 else s.packet false l i := by
  apply add_left_cancel (a:=s.u l)
  rw [initial,u_eq,←Finset.sum_add_distrib]
  refine Eq.trans (s.packet_sum false l).symm ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

theorem fork (l : Fin n) :
    s.Y (s.π.symm l) * s.invU (s.π.symm l) - s.a l * s.u l = (s.u l)^2 := by
  rw [invU, Equiv.apply_symm_apply,← b,← initial]
  ring

end UniformDigits.BinaryCompute.Seed

/-! Local tests of the exact finite indexing and both packet sums.
No masking hypothesis is assumed for the omitted ranks. -/
namespace UniformDigits.SymmetricCheck
open BinaryCompute BinaryChoice
open scoped Classical
open Finset
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem omitted_exact (v : Params) :
    Fintype.card {i : Rank v // omitted v i} = 3 := by
  let z : Rank v := ⟨0, by omega⟩
  let g : Rank v := ⟨nx v.B+1, by unfold bins; omega⟩
  let w : Rank v := ⟨bins v.B+1, by omega⟩
  have all : univ.filter (omitted v) = {z,g,w} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
      omitted_iff,Fin.ext_iff,z,g,w]
  have hz : z ∉ ({g,w} : Finset (Rank v)) := by
    simp only [mem_insert,mem_singleton,Fin.ext_iff,z,g,w]
    omega
  have hg : g ∉ ({w} : Finset (Rank v)) := by
    intro he
    have eq := congrArg Fin.val (Finset.mem_singleton.mp he)
    change nx v.B+1 = bins v.B+1 at eq
    unfold bins at eq
    omega
  rw [Fintype.card_subtype,all,card_insert_of_notMem hz,
    card_insert_of_notMem hg,card_singleton]

theorem exactly_one_slot (v : Params) (b : Bool) (i j : Rank v) :
    (grid v).pass b (bin v i) (bin v j) ↔
      ∃! t : Slot v, i = xRank v b ((indices v) t).1 ∧ j = yRank v b ((indices v) t).2 := by
  constructor
  · intro h
    obtain ⟨x,y,rfl,rfl⟩ := (pass v b _ _).mp h
    refine ⟨(indices v).symm (x,y),by simp,?_⟩
    rintro t ⟨l,r⟩
    apply (indices v).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (x_injective v b l.symm) (y_injective v b r.symm)
  · rintro ⟨t,⟨rfl,rfl⟩,_⟩
    exact selected v b _ _

variable {v : Params} {n : ℕ} (s : Seed v n)

theorem left_and_omitted (l : Fin n) :
    s.a l =
      (∑ i : Rank v, if low v false i then s.packet false l i else 0) +
      ∑ i : Rank v, if omitted v i then s.packet false l i else 0 := by
  rw [s.a_eq,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : high v false i
  · simp [omitted,hh,high_not_low hh]
  by_cases hl : low v false i <;> simp [omitted,hl,hh]

theorem all_packets (b : Bool) (l : Fin n) :
    s.operand b l =
      (∑ i : Rank v, if low v b i then s.packet b l i else 0) +
      (∑ i : Rank v, if high v b i then s.packet b l i else 0) +
      ∑ i : Rank v, if omitted v i then s.packet b l i else 0 := by
  rw [←s.packet_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have drop : omitted v i ↔ ¬ low v b i ∧ ¬ high v b i := Iff.rfl
  by_cases hh : high v b i
  · simp [drop,hh,high_not_low hh]
  by_cases hl : low v b i <;> simp [drop,hl,hh]

#print axioms omitted_exact
#print axioms exactly_one_slot
#print axioms left_and_omitted
#print axioms all_packets
#print axioms Seed.fork
#print axioms valid
#print axioms pass_groups
#print axioms chosen
#print axioms mask_cost
end UniformDigits.SymmetricCheck
