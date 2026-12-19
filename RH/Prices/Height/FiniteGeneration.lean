module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Monoid.TypeTags

/-!
# Indecomposable nonnegative count vectors and a uniform bound on remainders
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Multiplicative
variable {M : Type*} [CommMonoid M]

namespace Blocks
variable {ι : Type*} [Fintype ι]

def bill (g : ι → ℤ) (n : ι → ℕ) : ℤ := ∑ i, (n i:ℤ)*g i

lemma bill_add (g : ι → ℤ) (n m : ι → ℕ) :
    bill g (fun i => n i + m i) = bill g n + bill g m := by
  simp [bill, add_mul, Finset.sum_add_distrib]

lemma bill_single [DecidableEq ι] (g : ι → ℤ) (i : ι) (c : ℕ) :
    bill g (fun j => if j = i then c else 0) = (c:ℤ)*g i := by
  unfold bill
  rw [Finset.sum_eq_single i] <;> simp_all

/-- Remove one letter of the same weak sign as the bill. In a nonempty
    word with a negative bill at least one letter is strictly negative. -/
lemma step (g : ι → ℤ) (n : ι → ℕ) {W : ℕ} (hW : ∀ i, |g i| ≤ W)
    (pos : 0 < ∑ i, n i) :
    ∃ m : ι → ℕ, m ≤ n ∧ (∑ i, m i) + 1 = ∑ i, n i ∧
      (W ≤ bill g n → 0 ≤ bill g m ∧ bill g m ≤ bill g n) ∧
      (-(W:ℤ) ≤ bill g n ∧ bill g n < W →
        -(W:ℤ) ≤ bill g m ∧ bill g m < W) := by
  classical
  obtain ⟨i,ni,up,down⟩ : ∃ i, 0 < n i ∧
      (0 ≤ bill g n → 0 ≤ g i) ∧ (bill g n < 0 → g i < 0) := by
    rcases le_or_gt 0 (bill g n) with h|h
    · suffices ∃ i, 0 < n i ∧ 0 ≤ g i by
        obtain ⟨i,hi,gi⟩ := this
        exact ⟨i,hi,fun _ => gi,by omega⟩
      by_contra! bad
      have z : bill g n ≤ ∑ i, -(n i:ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases zero : n j = 0
        · simp [zero]
        simpa using mul_le_mul_of_nonneg_left (show g j ≤ -1 by have := bad j (by omega); omega)
          (Int.natCast_nonneg (n j))
      rw [Finset.sum_neg_distrib, ← Nat.cast_sum] at z
      omega
    · suffices ∃ i, 0 < n i ∧ g i < 0 by
        obtain ⟨i,hi,gi⟩ := this
        exact ⟨i,hi,by omega,fun _ => gi⟩
      by_contra! bad
      apply h.not_ge
      exact Finset.sum_nonneg fun i _ => by
        by_cases zero : n i = 0
        · simp [zero]
        exact mul_nonneg (Int.natCast_nonneg _) (bad _ (by omega))
  let d (j : ι) := if j = i then 1 else 0
  have dn : d ≤ n := by
    intro j
    by_cases e : j = i
    · simpa [d,e] using (show 1 ≤ n i by omega)
    simp [d,e]
  let m (j : ι) := n j - d j
  have he : (fun j => m j + d j) = n := funext fun j => Nat.sub_add_cancel (dn j)
  have l : ∑ j, d j = 1 := by rw [Finset.sum_eq_single i] <;> simp_all [d]
  have eq := bill_add g m d
  rw [he, show bill g d = g i by simp only [d, bill_single, Nat.cast_one, one_mul]] at eq
  have := abs_le.mp (hW i)
  refine ⟨m,fun _ => Nat.sub_le ..,?_,by omega,by omega⟩
  rw [← l, ← Finset.sum_add_distrib, he]

/-- If no nonempty subword has bill zero, deleting letters keeps giving
    new bills in the same interval. -/
lemma distinct_bills (g : ι → ℤ) (n : ι → ℕ) {W : ℕ} (hW : ∀ i, |g i| ≤ W)
    (ok : -(W:ℤ) ≤ bill g n ∧ bill g n < W)
    (no : ∀ d : ι → ℕ, d ≤ n → 0 < ∑ i,d i → bill g d ≠ 0) :
    ∃ s : Finset ℤ, s.card = (∑ i,n i)+1 ∧
      ∀ z ∈ s, (-(W:ℤ) ≤ z ∧ z < W) ∧ ∃ d ≤ n, bill g d = z := by
  classical
  induction hn : (∑ i,n i) using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases zero : k = 0
    · refine ⟨{bill g n},by simp [zero],?_⟩
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact ⟨ok,n,le_rfl,rfl⟩
    obtain ⟨m,le,len,_,bound⟩ := step g n hW (by omega)
    obtain ⟨s,card,entries⟩ := ih _ (by omega : ∑ i,m i < k) m (bound ok)
      (fun d h => no d (h.trans le)) rfl
    have fresh : bill g n ∉ s := by
      intro bad
      obtain ⟨d,hd,eq⟩ := (entries _ bad).2
      have hle : d ≤ n := hd.trans le
      have hsum : ∑ i,d i ≤ ∑ i,m i := Finset.sum_le_sum fun i _ => hd i
      let r i := n i - d i
      have split : (fun i => r i + d i) = n := funext fun i => Nat.sub_add_cancel (hle i)
      have same := bill_add g r d
      rw [split,eq] at same
      have l : (∑ i,r i)+(∑ i,d i) = ∑ i,n i := by rw [← Finset.sum_add_distrib,split]
      exact no r (fun _ => Nat.sub_le ..) (by omega) (by omega)
    refine ⟨insert (bill g n) s, by rw [Finset.card_insert_of_notMem fresh,card]; omega,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact ⟨ok,n,le_rfl,rfl⟩
    obtain ⟨hz,d,hd,eq⟩ := entries _ h
    exact ⟨hz,d,hd.trans le,eq⟩

variable {M : Type*} [CommMonoid M]

def eval (u : ι → M) (n : ι → ℕ) : M := ∏ i, u i ^ n i

def Split (g : ι → ℤ) (n d : ι → ℕ) : Prop :=
  d ≤ n ∧ 0 < ∑ i,d i ∧ (∑ i,d i) < ∑ i,n i ∧ 0 ≤ bill g d ∧ bill g d ≤ bill g n

/-- A count vector is kept only if it does not split into two shorter
nonempty vectors whose weights are both nonnegative. -/
def Basic (g : ι → ℤ) (W : ℕ) (n : ι → ℕ) :=
  0 < ∑ i,n i ∧ (∑ i,n i) ≤ 2*W ∧ 0 ≤ bill g n ∧ ¬ ∃ d, Split g n d

def library (u : ι → M) (g : ι → ℤ) (W : ℕ) : Set M :=
  eval u '' {n | Basic g W n}

lemma library_finite (u : ι → M) (g : ι → ℤ) (W : ℕ) :
    (library u g W).Finite := by
  refine (Set.finite_range (fun q : ι → Fin (2*W + 1) => eval u (fun i => (q i).val))).subset ?_
  rintro _ ⟨n,⟨_,hn,_⟩,rfl⟩
  exact ⟨fun i => ⟨n i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hn)⟩, rfl⟩

lemma decompose (u : ι → M) (g : ι → ℤ) {W : ℕ} (hw : 1 ≤ W)
    (hW : ∀ i, |g i| ≤ W) (n : ι → ℕ) (nonneg : 0 ≤ bill g n) :
    eval u n ∈ Submonoid.closure (library u g W) := by
  classical
  induction h : (∑ i, n i) using Nat.strong_induction_on generalizing n with
  | h total ih =>
    by_cases pos : (∑ i,n i) = 0
    · have hn (i) : n i = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans pos.le)
      simp [eval,hn]
    by_cases atom : Basic g W n
    · exact Submonoid.subset_closure ⟨n,atom,rfl⟩
    obtain ⟨d,hd,hdpos,lt,h0,hb⟩ : ∃ d : ι → ℕ, d ≤ n ∧ 0 < ∑ i,d i ∧
        (∑ i,d i) < total ∧ 0 ≤ bill g d ∧ bill g d ≤ bill g n := by
      by_cases small : (∑ i,n i) ≤ 2*W
      · by_cases split : ∃ d, Split g n d
        · simpa only [Split,h] using split
        · exact (atom ⟨Nat.pos_of_ne_zero pos,small,nonneg,split⟩).elim
      obtain ⟨m,le,len,large,bound⟩ := step g n hW (by omega)
      by_cases hi : W ≤ bill g n
      · exact ⟨m,le,by omega,by omega,large hi⟩
      have em : ∃ d : ι → ℕ, d ≤ m ∧ 0 < ∑ i,d i ∧ bill g d = 0 := by
        by_contra! no
        obtain ⟨s,card,entries⟩ := distinct_bills g m hW (bound (by omega)) no
        have sub : s ⊆ Finset.Ico (-(W:ℤ)) W :=
          fun _ hz => Finset.mem_Ico.mpr (entries _ hz).1
        have := Finset.card_le_card sub
        rw [Int.card_Ico] at this
        omega
      obtain ⟨d,dm,pos,zero⟩ := em
      have l : ∑ i,d i ≤ ∑ i,m i := Finset.sum_le_sum fun i _ => dm i
      exact ⟨d,dm.trans le,pos,by omega,zero.ge,zero.le.trans nonneg⟩
    let t i := n i - d i
    have he : (fun i => t i + d i) = n := funext fun i => Nat.sub_add_cancel (hd i)
    have eq := bill_add g t d
    rw [he] at eq
    have l : (∑ i,t i)+(∑ i,d i) = ∑ i,n i := by rw [← Finset.sum_add_distrib,he]
    have tm := ih _ (by omega : (∑ i,t i) < total) t (by omega) rfl
    have dm := ih _ lt d h0 rfl
    rw [← he]
    simp only [eval, pow_add, Finset.prod_mul_distrib]
    exact Submonoid.mul_mem _ tm dm

lemma weighted (w : M →* Multiplicative ℤ) (u : ι → M) (n : ι → ℕ) :
    toAdd (w (eval u n)) = bill (fun i => toAdd (w (u i))) n := by
  simp [eval, map_prod, toAdd_prod, toAdd_pow, bill]

end Blocks

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
