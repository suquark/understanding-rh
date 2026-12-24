module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Monoid.TypeTags

/-! # Short nonnegative products
Index occurrences, so a cut removes a subset even if some letters repeat. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Blocks
open Finset Multiplicative
open scoped Classical Pointwise

variable {I : Type} {M : Type*} [CommMonoid M] {W : ℕ}

/-- Delete a letter with the sign of the remaining sum. -/
private lemma step [DecidableEq I] (g : I → ℤ) (s : Finset I) (ne : s.Nonempty)
    (bound : ∀ i ∈ s, |g i| ≤ W) :
    ∃ i ∈ s, (W ≤ ∑ j ∈ s, g j → 0 ≤ g i ∧ g i ≤ ∑ j ∈ s, g j) ∧
      (∑ j ∈ s, g j ∈ Ico (-(W:ℤ)) W → ∑ j ∈ s.erase i, g j ∈ Ico (-(W:ℤ)) W) := by
  obtain ⟨i,hi,sign⟩ : ∃ i ∈ s, (0 ≤ ∑ j ∈ s, g j ↔ 0 ≤ g i) := by
    by_cases h : 0 ≤ ∑ j ∈ s, g j
    · simp only [h,true_iff]
      by_contra! bad
      exact (sum_neg bad ne).not_ge h
    simp only [h,false_iff,not_le]
    by_contra! bad
    exact h (sum_nonneg bad)
  have := abs_le.mp (bound i hi)
  have := sum_erase_add s g hi
  simp only [mem_Ico]
  exact ⟨i,hi,by omega,by omega⟩

/-- A repeated remaining sum would give a nonempty zero-sum subset.
Delete each sum from the set of possibilities as it occurs. -/
private lemma room [DecidableEq I] (g : I → ℤ) (s : Finset I) (bound : ∀ i ∈ s, |g i| ≤ W)
    (inside : ∑ i ∈ s, g i ∈ Ico (-(W:ℤ)) W)
    (no : ∀ d ⊆ s, 0 < d.card → ∑ i ∈ d, g i ≠ 0)
    (a : Finset ℤ) (cover : ∀ d ⊆ s, ∑ i ∈ d, g i ∈ Ico (-(W:ℤ)) W → ∑ i ∈ d, g i ∈ a) :
    s.card < a.card := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    have mem := cover _ (Subset.refl s) inside
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact card_pos.mpr ⟨_,mem⟩
    obtain ⟨i,hi,_,next⟩ := step g s ne bound
    have sub := erase_subset i s
    suffices (s.erase i).card < (a.erase (∑ j ∈ s,g j)).card by
      rw [card_erase_of_mem mem] at this
      have := card_erase_add_one hi
      omega
    apply ih _ (erase_ssubset hi) (fun _ h => bound _ (sub h)) (next inside)
      (fun d h => no d (h.trans sub))
    intro d hd b
    have le := hd.trans sub
    refine mem_erase.mpr ⟨?_,cover d le b⟩
    have nz := no (s \ d) sdiff_subset (by
      rw [card_sdiff_of_subset le]
      exact Nat.sub_pos_of_lt (card_lt_card (Finset.ssubset_of_subset_of_ssubset hd (erase_ssubset hi))))
    have := sum_sdiff (f:=g) le
    omega

def Split (g : I → ℤ) (s d : Finset I) :=
  d ⊂ s ∧ 0 < d.card ∧ 0 ≤ ∑ i ∈ d,g i ∧ ∑ i ∈ d,g i ≤ ∑ i ∈ s,g i

/-- All terms are tested only on their occurrences. Reordering a term
does not change whether it can split into two nonnegative products. -/
def library (D : Finset M) (w : M →* Multiplicative ℤ) (W : ℕ) : Set M :=
  {x | ∃ (I : Type) (s : Finset I) (v : I → M), (∀ i ∈ s, v i ∈ D) ∧
    0 < s.card ∧ s.card ≤ 2*W ∧ 0 ≤ toAdd (w x) ∧
    (¬ ∃ d, Split (fun i => toAdd (w (v i))) s d) ∧ ∏ i ∈ s, v i = x}

lemma library_finite (D : Finset M) (w : M →* Multiplicative ℤ) (W : ℕ) :
    (library D w W).Finite := by
  have fin (n : ℕ) : ((D : Set M)^n).Finite := by
    induction n with
    | zero => rw [pow_zero]; exact Set.finite_one
    | succ n ih => rw [pow_succ]; exact ih.mul D.finite_toSet
  refine ((range (2*W+1)).finite_toSet.biUnion (fun n _ => fin n)).subset ?_
  rintro _ ⟨I,s,v,h,_,len,_,_,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le len),?_⟩
  rw [← prod_const]
  exact (Set.mem_finsetProd _ _ _).mpr ⟨v,fun h' => h _ h',rfl⟩

lemma valid {D : Finset M} {w : M →* Multiplicative ℤ} {x}
    (hx : x ∈ library D w W) :
    0 ≤ toAdd (w x) ∧ x ∈ Submonoid.closure (D : Set M) := by
  obtain ⟨I,s,v,h,_,_,nn,_,rfl⟩ := hx
  exact ⟨nn,Submonoid.prod_mem _ (fun i hi => Submonoid.subset_closure (h i hi))⟩

lemma decompose (D : Finset M) (w : M →* Multiplicative ℤ) (hw : 1 ≤ W)
    (hW : ∀ y ∈ D, |toAdd (w y)| ≤ W) {x : M}
    (hx : x ∈ Submonoid.closure (D : Set M)) (nn : 0 ≤ toAdd (w x)) :
    x ∈ Submonoid.closure (library D w W) := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, x ∈ (D : Set M)^n := by
    clear nn
    induction hx using Submonoid.closure_induction with
    | mem x h => exact ⟨1,by rwa [pow_one]⟩
    | one => exact ⟨0,by simp⟩
    | mul _ _ _ _ a b =>
      obtain ⟨i,hi⟩ := a
      obtain ⟨j,hj⟩ := b
      exact ⟨i+j,by rw [pow_add]; exact Set.mul_mem_mul hi hj⟩
  obtain ⟨v,hv,rfl⟩ := Set.mem_pow_iff_prod.mp hn
  let g i := toAdd (w (v i))
  have bound (i) := hW (v i) (hv i)
  simp only [map_prod,toAdd_prod] at nn
  generalize (univ : Finset (Fin n)) = s at nn ⊢
  change 0 ≤ ∑ i ∈ s, g i at nn
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|live
    · simp
    by_cases split : ∃ d, Split g s d
    · obtain ⟨d,ds,pos,ok,le⟩ := split
      have lt : s \ d ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq => by
        have t := card_sdiff_of_subset ds.1
        rw [eq] at t
        have := card_lt_card ds
        omega⟩
      have := sum_sdiff (f:=g) ds.1
      rw [← prod_sdiff ds.1]
      exact Submonoid.mul_mem _ (ih _ lt (by omega)) (ih _ ds ok)
    refine Submonoid.subset_closure ⟨_,s,v,fun i _ => hv i,live.card_pos,?_,
      by rwa [map_prod,toAdd_prod],split,rfl⟩
    by_contra! big
    obtain ⟨i,hi,high,inside⟩ := step g s live (W:=W) (fun j _ => bound j)
    by_cases large : W ≤ ∑ i ∈ s,g i
    · exact split ⟨{i},Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi,fun eq =>
        by rw [← eq,card_singleton] at big; omega⟩,by simp,by simpa using high large⟩
    have no (d) (hd : d ⊆ s.erase i) (pos : 0 < d.card) (zero : ∑ j ∈ d,g j = 0) : False :=
      split ⟨d,Finset.ssubset_of_subset_of_ssubset hd (erase_ssubset hi),pos,zero.ge,zero.le.trans nn⟩
    have r := room g (s.erase i) (W:=W) (fun j _ => bound j)
      (inside (mem_Ico.mpr (by omega))) no _ (fun _ _ h => h)
    rw [Int.card_Ico] at r
    have := card_erase_add_one hi
    omega

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Blocks
