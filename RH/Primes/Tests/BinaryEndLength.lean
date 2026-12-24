import RH.Primes.Tests.BinaryEndGaps

/-! The length of the exceptional set is determined exactly by the scan.
The same rational intervals give the initial output sensors. -/

noncomputable section
open Finset Real MeasureTheory
namespace Disk.Binary

variable {J t : ℕ} {e : Fin (C J t) → ℤ} {d : ℚ × ℚ}

theorem failed_pos (h : d ∈ failed J t e) : 0 < (d.1:ℝ) ∧ 0 < (d.2:ℝ) := by
  have hb : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
  obtain ⟨l,lt,_⟩ := failed_bounds h
  have p := (one_div_pos.mpr hb).trans_le l
  exact ⟨p,p.trans lt⟩

def logGap (d : ℚ × ℚ) := Set.Ioc (log (d.1:ℝ)) (log (d.2:ℝ))

theorem logGap_iff (hd : d ∈ failed J t e) (u : ℝ) :
    u ∈ logGap d ↔ exp u ∈ Set.Ioc (d.1:ℝ) (d.2:ℝ) := by
  obtain ⟨p,q⟩ := failed_pos hd
  rw [logGap,Set.mem_Ioc,log_lt_iff_lt_exp p,le_log_iff_exp_le q]
  rfl

private theorem right_end (h : d ∈ gaps (cutMarks J t e)) :
    (d.2:ℝ) ∈ Set.Ioc (d.1:ℝ) (d.2:ℝ) :=
  ⟨Rat.cast_lt.mpr (mem_gaps.mp h).2.2.1, le_rfl⟩

/-- The leftmost endpoint is the only possible discrepancy. -/
theorem bad_sdiff (J t : ℕ) (e : Fin (C J t) → ℤ) :
    bad J t e \ {-log (b t)} = ⋃ d ∈ failed J t e, logGap d := by
  have hb : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
  have left : exp (-log (b t)) = 1/(b t:ℝ) := by rw [exp_neg,exp_log hb,one_div]
  ext u
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨⟨⟨l,r⟩,fail⟩,ne⟩
    have hn : u ≠ -log (b t) := ne
    have lo : ((1/(b t:ℚ):ℚ):ℝ) < exp u := by
      push_cast
      rw [← left,exp_lt_exp]
      exact lt_of_le_of_ne l (Ne.symm hn)
    have hi : exp u ≤ ((b t:ℚ):ℝ) := by
      push_cast
      exact (le_log_iff_exp_le hb).mp r
    obtain ⟨i,gap,low,high,li,ri⟩ := gaps_cover (lower_mark e) (upper_mark e) lo hi
    have hi : i ∈ failed J t e := by
      apply mem_failed.mpr
      refine ⟨gap,low,high,?_⟩
      rwa [selected_on_gap gap (right_end gap) (show exp u ∈ _ from ⟨li,ri⟩)]
    exact ⟨i,hi,(logGap_iff hi u).mpr ⟨li,ri⟩⟩
  · rintro ⟨i,hi,h⟩
    have hu := (logGap_iff hi u).mp h
    obtain ⟨l,lt,r⟩ := failed_bounds hi
    have low : -log (b t) < u := exp_lt_exp.mp (left.trans_lt (l.trans_lt hu.1))
    have high : u ≤ log (b t) := (le_log_iff_exp_le hb).mpr (hu.2.trans r)
    refine ⟨⟨⟨low.le,high⟩,?_⟩,low.ne'⟩
    obtain ⟨gap,_,_,no⟩ := mem_failed.mp hi
    rwa [selected_on_gap gap hu (right_end gap)]

theorem bad_length (J t : ℕ) (e : Fin (C J t) → ℤ) :
    volume (bad J t e) =
      ENNReal.ofReal (∑ d ∈ failed J t e, (log (d.2:ℝ) - log (d.1:ℝ))) := by
  have disj : Set.PairwiseDisjoint (↑(failed J t e)) logGap := by
    intro x hx y hy ne
    rcases failed_sep hx hy ne with h|h
    · exact Set.Ioc_disjoint_Ioc_of_le (log_le_log (failed_pos hx).2 h)
    · exact (Set.Ioc_disjoint_Ioc_of_le (log_le_log (failed_pos hy).2 h)).symm
  have null : volume {-log (b t)} = 0 := measure_singleton _
  rw [← measure_sdiff_null null,bad_sdiff,measure_biUnion_finset disj
    (fun _ _ => measurableSet_Ioc),ENNReal.ofReal_sum_of_nonneg]
  · exact sum_congr rfl fun _ _ => Real.volume_Ioc
  · intro i hi
    exact sub_nonneg.mpr (log_le_log (failed_pos hi).1 (failed_bounds hi).2.1.le)

end Disk.Binary
