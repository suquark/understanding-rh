module
public import RH.Tensor.Crossing.States
import Mathlib.Data.Finsupp.Order

/-! For the scale test, count partitions without listing them. In row k
only parts of size at most k occur. The empty partition counts once. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset

private def small (k b : ℕ) := (states b).filter fun s => s.support ⊆ range k

private lemma small_mem {s : State} {k b : ℕ} :
    s ∈ small k b ↔ weight s ≤ b ∧ ∀ i, k ≤ i → s i = 0 := by
  simp only [small,mem_filter,mem_states_nat,subset_iff,Finsupp.mem_support_iff,mem_range]
  exact and_congr_right fun _ => forall_congr' fun _ => by omega

private lemma step (k b : ℕ) :
    #(small (k+1) b) = #(small k b) + if k < b then #(small (k+1) (b-(k+1))) else 0 := by
  rw [← card_filter_add_card_filter_not (fun s => s k = 0)]
  congr 1
  · congr 1
    ext s
    simp only [mem_filter,small_mem]
    exact ⟨fun ⟨⟨l,h⟩,z⟩ => ⟨l,fun i hi => by
      rcases eq_or_lt_of_le hi with rfl|lt
      · exact z
      exact h i lt⟩,fun ⟨l,h⟩ => ⟨⟨l,fun i hi => h i (by omega)⟩,h k le_rfl⟩⟩
  split
  · next h =>
    let add (s : State) := s + Finsupp.single k 1
    have good (s : State) : s ∈ small (k+1) (b-(k+1)) ↔ add s ∈ small (k+1) b := by
      have e : weight (add s) = weight s + (k+1) := by
        change (s + Finsupp.single k 1).sum (fun i v => (i+1)*v) = _
        rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ => Nat.mul_add _),
          Finsupp.sum_single_index (mul_zero _),mul_one]
        rfl
      rw [small_mem,small_mem,e]
      exact and_congr (by omega) (forall_congr' fun i => forall_congr' fun hi => by
        simp [add,show k ≠ i by omega])
    rw [← card_image_of_injective (small (k+1) (b-(k+1))) (show Function.Injective add from
      fun s t e => add_right_cancel e)]
    congr 1
    ext s
    rw [mem_filter,mem_image]
    refine ⟨fun ⟨m,z⟩ => ?_,by rintro ⟨v,t,rfl⟩;exact ⟨(good v).mp t,by simp [add]⟩⟩
    have e : add (s - Finsupp.single k 1) = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    exact ⟨_,(good _).mpr (e.symm ▸ m),e⟩
  · next h =>
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨m,z⟩ := mem_filter.mp hs
    have := (weight_le s k).trans (small_mem.mp m).1
    exact h ((Nat.le_mul_of_pos_right _ (show 0 < s k by omega)).trans this)

def counts (B k : ℕ) : Array ℕ :=
  k.fold (fun j _ last => (B+1).fold (fun i _ row => row.push
    (last[i]?.getD 0 + if j < i then row[i-(j+1)]?.getD 0 else 0)) #[])
    (Array.replicate (B+1) 1)

private lemma counts_ok {b B : ℕ} (h : b ≤ B) (k : ℕ) :
    (counts B k)[b]? = some #(small k b) := by
  induction k generalizing b with
  | zero =>
    have empty : small 0 b = {0} := by
      ext s
      simp only [small_mem,mem_singleton,Nat.zero_le,forall_const]
      exact ⟨fun h => Finsupp.ext h.2,by rintro rfl; simp⟩
    simp [counts,Nat.lt_succ_of_le h,empty]
  | succ j ih =>
    let scan (n : ℕ) := n.fold (fun i _ (row : Array ℕ) => row.push
      ((counts B j)[i]?.getD 0 + if j < i then row[i-(j+1)]?.getD 0 else 0)) #[]
    have ok (n : ℕ) (h : n ≤ B+1) :
        (scan n).size = n ∧ ∀ i < n, (scan n)[i]? = some #(small (j+1) i) := by
      induction n with
      | zero => simp [scan]
      | succ n hin =>
        obtain ⟨e,r⟩ := hin (by omega)
        unfold scan
        rw [Nat.fold_succ,Array.size_push,e]
        refine ⟨rfl,fun i hi => ?_⟩
        rw [Array.getElem?_push,e]
        split
        · next eq =>
          subst i
          rw [ih (by omega),step]
          by_cases t : j < n
          · simp only [t,↓reduceIte];rw [r _ (by omega)];rfl
          · simp [t]
        · exact r _ (by omega)
    unfold counts
    rw [Nat.fold_succ]
    exact (ok _ le_rfl).2 b (Nat.lt_succ_of_le h)

def count (B : ℕ) := (counts B B)[B]?.getD 0

theorem count_eq (B : ℕ) : count B = population B := by
  have eq : small B B = states B := filter_true_of_mem fun s h i hi =>
    mem_range.mpr ((support_lt hi).trans_le (mem_states_nat.mp h))
  rw [count,counts_ok le_rfl,eq]
  rfl

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
