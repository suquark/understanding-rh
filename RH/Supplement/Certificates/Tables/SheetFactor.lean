module
public import RH.Certificates.Tables.ReadJobs

/-! Recover the local factors of a rational matrix by varying one
site at a time from a nonzero entry b. Summing over matching indices
computes the unique index selected by the layout. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Certified.RationalRead
namespace Certified.RationalRead.Slice

variable {X : Type} [Fintype X] (t : X → ℚ) (D : Finset Grid) (R : Grid → X → X → Bool)

def ratio (b : X) (s : Grid) (x : X) : ℚ :=
  let A := Finset.univ.filter fun z => ∀ i ∈ D, R i z (if i = s then x else b) = true
  (∑ z ∈ A, t z) / t b

variable (L : Layout Grid X) (covers : ∀ i ∈ L.supp, i ∈ D)
  (reads : ∀ s i j, R s i j = true ↔ L.rel s i j)
include covers reads

theorem ratio_eq (b : X) (s : Grid) (x z : X)
    (hz : ∀ i, L.rel i z (if i = s then x else b)) :
    ratio t D R b s x = t z / t b := by
  unfold ratio
  dsimp only
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun i _ => (reads i _ _).mpr (hz i)⟩)]
  intro k hk diff
  apply (diff (L.separate ?_)).elim
  intro i
  by_cases h : i ∈ D
  · exact L.trans ((reads i _ _).mp ((Finset.mem_filter.mp hk).2 i h)) (L.symm (hz i))
  exact L.rel_of_notMem (fun hi => h (covers i hi)) _ _

theorem constant (b : X) (s : Grid) : L.At s (ratio t D R b s) := by
  intro x y h
  obtain ⟨z,hz⟩ := L.glue x (fun i => if i = s then x else b)
  rw [ratio_eq t D R L covers reads b s x z hz,eq_comm]
  apply ratio_eq t D R L covers reads
  intro i
  by_cases e : i = s
  · subst i
    simpa using L.trans (show L.rel s z x from by simpa using hz s) h
  simpa [e] using hz i

/-- A change at s cancels every factor except the one at s.
Factors outside D are constant and therefore contribute ratio one. -/
theorem expand (ok : L.Pure t) (b : X) (nz : t b ≠ 0) (x : X) :
    t x = t b * ∏ s ∈ D, ratio t D R b s x := by
  obtain ⟨I,c,f,loc,form⟩ := ok
  rw [form,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at nz
  have one (s : Grid) :
      ratio t D R b s x = ∏ i ∈ I, if i = s then f i x / f i b else 1 := by
    obtain ⟨z,hz⟩ := L.glue x (fun i => if i = s then x else b)
    rw [ratio_eq t D R L covers reads b s x z hz,form z,form b,
      mul_div_mul_left _ _ nz.1,← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [loc i _ _ (hz i)]
    split
    · rfl
    · exact div_self (nz.2 i hi)
  have each (i : Grid) (hi : i ∈ I) :
      (∏ s ∈ D, if i = s then f i x / f i b else 1) = f i x / f i b := by
    by_cases h : i ∈ D
    · simp [h]
    have e := loc i x b (L.rel_of_notMem (fun g => h (covers i g)) _ _)
    simp [e,nz.2 i hi]
  rw [Finset.prod_congr rfl (fun s _ => one s),Finset.prod_comm,Finset.prod_congr rfl each,
    Finset.prod_div_distrib,form x,form b,mul_assoc,
    mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr nz.2)]

end Certified.RationalRead.Slice
end
