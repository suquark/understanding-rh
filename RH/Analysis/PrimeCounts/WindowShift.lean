import RH.Analysis.PrimeCounts.WindowSlope
open Finset
noncomputable section
namespace Disk

lemma anti {α : ℝ} (ha : 0 < α) (T : ℝ) (k : ℕ) : Antitone (left α T k) := by
  intro x y h
  let u := α*max (T+x) 0
  let v := α*max (T+y) 0
  have b : u ≤ v := by unfold u v; gcongr
  have e := decreasing (show 0 ≤ u by unfold u; positivity) (sub_nonneg.mpr b) k
  rw [add_sub_cancel] at e
  exact e

lemma subprob {α c : ℝ} (T x : ℝ) (k : ℕ) (ha : 0 < α) (hc : 0 ≤ c) (s : Finset ℤ) :
    ∑ i ∈ s, profile α T c k (x+i*c) ≤ 1 := by
  let f (i : ℤ) := left α T k (x+i*c)
  have aux : s.Nonempty → ∃ i ∈ s, ∑ j ∈ s, profile α T c k (x+j*c) ≤ f i ∧
      ∀ j ∈ s, i ≤ j := by
    induction s using Finset.induction_on_min with
    | empty => simp
    | insert i s lt ih =>
      intro _
      refine ⟨i,mem_insert_self _ _,?_, by simp; exact fun j hj => (lt j hj).le⟩
      rw [sum_insert (show i ∉ s from fun h => lt_irrefl _ (lt i h))]
      unfold profile
      by_cases h : s.Nonempty
      · obtain ⟨j,hjs,hj,_⟩ := ih h
        have ij : i+1 ≤ j := lt j hjs
        have v : x+i*c+c ≤ x+j*c := by
          have eq : x+(↑(i+1:ℤ):ℝ)*c = x+i*c+c := by push_cast; ring
          rw [← eq]; gcongr
        have := hj.trans (anti ha T k v)
        unfold profile at this; linarith
      · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
        have pos : 0 ≤ left α T k (x+i*c+c) := cut_nn (by positivity) k
        linarith
  by_cases h : s.Nonempty
  · obtain ⟨i,_,hi,_⟩ := aux h
    exact hi.trans (cut_le (by positivity) k)
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem translate {T c α p u : ℝ} (k : ℕ) (hc : 0 ≤ c) (hx : 0 ≤ p+u) :
    profile α T c k (p-T+u) = win (α*(p+u)) (α*c) k := by
  unfold profile left win
  rw [show T+(p-T+u) = p+u by ring, show T+(p-T+u+c) = p+u+c by ring,
    max_eq_left hx, max_eq_left (add_nonneg hx hc), mul_add α (p+u)]
end Disk
