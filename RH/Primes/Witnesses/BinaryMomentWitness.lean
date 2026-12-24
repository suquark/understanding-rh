import RH.Primes.Tests.BinaryEndScan

/-! Search a closed rational interval for an integer-test witness.
The endpoint tests matter even if the whole open interval fails.
The minimum is among the finitely many tested rationals. -/

open Finset
namespace Disk.Binary

def probePoints (E : Finset ℚ) (l r : ℚ) : Finset ℚ :=
  (insert l (insert r E)).filter (fun s => l ≤ s ∧ s ≤ r)

def firstTrue (E : Finset ℚ) (test : ℚ → Bool) : Option ℚ :=
  let good := E.filter (fun s => test s = true)
  if h : good.Nonempty then some (good.min' h) else none

def firstWitness (J t : ℕ) (e : Fin (C J t) → ℤ) (l r : ℚ) : Option ℚ :=
  firstTrue (probePoints (marks J t e) l r) (passAt J t e)

theorem mark_is_probe {E : Finset ℚ} {l r s : ℚ} (hs : s ∈ insert l (insert r E))
    (hl : l ≤ s) (hr : s ≤ r) : s ∈ probePoints E l r :=
  mem_filter.mpr ⟨hs,hl,hr⟩

theorem probe_bounds {E : Finset ℚ} {l r s : ℚ} (hs : s ∈ probePoints E l r) :
    l ≤ s ∧ s ≤ r :=
  (mem_filter.mp hs).2

theorem firstTrue_iff (E : Finset ℚ) (test : ℚ → Bool) (s : ℚ) :
    firstTrue E test = some s ↔ s ∈ E ∧ test s = true ∧
      ∀ x ∈ E, test x = true → s ≤ x := by
  unfold firstTrue
  dsimp only
  split
  · rename_i h
    rw [Option.some.injEq]
    obtain ⟨mem,pass⟩ := mem_filter.mp (min'_mem _ h)
    constructor
    · rintro rfl
      exact ⟨mem,pass,fun x hx ht => min'_le _ _ (mem_filter.mpr ⟨hx,ht⟩)⟩
    · rintro ⟨hs,yes,least⟩
      exact le_antisymm (min'_le _ _ (mem_filter.mpr ⟨hs,yes⟩)) (least _ mem pass)
  · rename_i no
    exact iff_of_false (by simp) fun h => no ⟨s,mem_filter.mpr ⟨h.1,h.2.1⟩⟩

theorem firstTrue_exists {E : Finset ℚ} {test : ℚ → Bool} {s : ℚ}
    (hs : s ∈ E) (ht : test s = true) : ∃ v, firstTrue E test = some v := by
  have h : (E.filter fun v => test v = true).Nonempty := ⟨s,mem_filter.mpr ⟨hs,ht⟩⟩
  exact ⟨_,dite_eq_left h⟩

variable {J t : ℕ} {e : Fin (C J t) → ℤ} {l r s : ℚ}

theorem firstWitness_iff :
    firstWitness J t e l r = some s ↔ s ∈ probePoints (marks J t e) l r ∧
      Pass (m J t) (selected J t e s) ∧
      ∀ v ∈ probePoints (marks J t e) l r, Pass (m J t) (selected J t e v) → s ≤ v := by
  simp only [firstWitness,firstTrue_iff,passAt_iff]

/-- Move x to the first marked point at or above it, adjoining r as a
possible last point. Since the left inequalities are strict and the
right inequalities are weak, this preserves the entire set of primes. -/
theorem representative (e : Fin (C J t) → ℤ) {x : ℝ} (hx : x ∈ Set.Icc (l:ℝ) (r:ℝ)) :
    ∃ s ∈ probePoints (marks J t e) l r, x ≤ s ∧ selected J t e x = selected J t e s := by
  classical
  let E := (insert r (marks J t e)).filter (fun s : ℚ => x ≤ (s:ℝ))
  have hr : r ∈ E := mem_filter.mpr ⟨mem_insert_self ..,hx.2⟩
  obtain ⟨s,hs,least⟩ := exists_min_image E id ⟨r,hr⟩
  obtain ⟨mem,xs⟩ := mem_filter.mp hs
  refine ⟨s,mark_is_probe (mem_insert_of_mem mem) (Rat.cast_le.mp (hx.1.trans xs))
    (least _ hr),xs,?_⟩
  have same (a : ℚ) (ha : a ∈ marks J t e) : x ≤ (a:ℝ) ↔ (s:ℝ) ≤ a :=
    ⟨fun xa => Rat.cast_le.mpr (least _ (mem_filter.mpr ⟨mem_insert_of_mem ha,xa⟩)),xs.trans⟩
  ext p
  rw [mem_selected,mem_selected]
  refine and_congr_right fun hp => exists_congr fun i => and_congr ?_ ?_
  · simpa only [not_le] using not_congr (same _ (endpoint_mark e hp i _ (Or.inl rfl)))
  · exact same _ (endpoint_mark e hp i _ (Or.inr rfl))

theorem firstWitness_spec (_hl : 1/(b t:ℚ) ≤ l) (_hr : r ≤ (b t:ℚ))
    (e : Fin (C J t) → ℤ) :
    (∃ x ∈ Set.Icc (l:ℝ) (r:ℝ), Pass (m J t) (selected J t e x)) ↔
    ∃ s : ℚ, firstWitness J t e l r = some s ∧ l ≤ s ∧ s ≤ r ∧
      Pass (m J t) (selected J t e s) := by
  constructor
  · rintro ⟨x,hx,pass⟩
    obtain ⟨q,hq,_,eq⟩ := representative e hx
    rw [eq] at pass
    obtain ⟨s,found⟩ := firstTrue_exists hq ((passAt_iff J t e q).mpr pass)
    have info := firstWitness_iff.mp (show firstWitness J t e l r = some s from found)
    exact ⟨s,found,(probe_bounds info.1).1,(probe_bounds info.1).2,info.2.1⟩
  · rintro ⟨s,_,lo,hi,pass⟩
    exact ⟨s,⟨Rat.cast_le.mpr lo,Rat.cast_le.mpr hi⟩,pass⟩

theorem firstWitness_none (hl : 1/(b t:ℚ) ≤ l) (hr : r ≤ (b t:ℚ))
    (e : Fin (C J t) → ℤ) :
    firstWitness J t e l r = none ↔
      ∀ x ∈ Set.Icc (l:ℝ) (r:ℝ), ¬ Pass (m J t) (selected J t e x) := by
  constructor
  · intro no x hx pass
    obtain ⟨s,h,_⟩ := (firstWitness_spec hl hr e).mp ⟨x,hx,pass⟩
    simp [no] at h
  · intro fail
    cases h : firstWitness J t e l r with
    | none => rfl
    | some s =>
      obtain ⟨mem,yes,_⟩ := firstWitness_iff.mp h
      obtain ⟨lo,hi⟩ := probe_bounds mem
      exact (fail s ⟨Rat.cast_le.mpr lo,Rat.cast_le.mpr hi⟩ yes).elim

end Disk.Binary
