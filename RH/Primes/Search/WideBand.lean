import RH.Primes.Bands.BinaryIntervalsMesh
import RH.Primes.Tests.BinaryEndLength
import RH.Primes.Bands.BandOps

/-! One rational pair per failed gap. Division by X preserves the
logarithmic lengths. For the prime estimate use the list at the right
endpoint throughout this closed interval. -/

open Finset Real MeasureTheory Disk.Binary Disk.Binary.Intervals Disk.Binary.Sensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Restart (Prints liftPair)
namespace RampWindow.Wide

variable {J t : ℕ} {e : Fin (C J t) → ℤ}

def gapTable (e : Fin (C J t) → ℤ) : Restart.Table :=
  (failed J t e).image fun d => (d.1/X J t,d.2/X J t)

noncomputable section

private def failedBand (e : Fin (C J t) → ℤ) : Band where
  intervals := (failed J t e).image liftPair
  pos := by
    intro _ hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    exact (failed_pos hd).1
  lt := by
    intro _ hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    exact (failed_bounds hd).2.1
  separated := by
    intro _ hu _ hv ne
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    exact failed_sep hd hg (fun h => ne (congrArg liftPair h))

def gapBand (e : Fin (C J t) → ℤ) : Band :=
  (failedBand e).div (Nat.cast_pos.mpr (X_pos J t))

theorem gap_print (e : Fin (C J t) → ℤ) : Prints (gapTable e) (gapBand e) := by
  change ((failed J t e).image liftPair).image
    (fun d => (d.1/(X J t:ℝ),d.2/(X J t:ℝ))) = (gapTable e).image liftPair
  rw [gapTable,image_image,image_image]
  refine image_congr fun d _ => ?_
  simp [liftPair]

theorem gap_record (a : Piece (gapBand e)) :
    ∃ d ∈ failed J t e, a.val = ((d.1:ℝ)/X J t,(d.2:ℝ)/X J t) := by
  obtain ⟨u,hu,h⟩ := mem_image.mp a.property
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
  exact ⟨d,hd,h.symm⟩

theorem gap_card (e : Fin (C J t) → ℤ) : (gapBand e).card ≤ 4*C J t*U J t := by
  rw [gapBand,Band.card_div]
  exact card_image_le.trans (failed_count e)

theorem gap_length (excess : ENNReal.ofReal cap ≤ volume (bad J t e)) :
    cap ≤ (gapBand e).logLength := by
  have inj : Function.Injective liftPair := by
    intro u v h
    exact Prod.ext (Rat.cast_injective (congrArg Prod.fst h))
      (Rat.cast_injective (congrArg Prod.snd h))
  rw [gapBand,Band.logLength_div,Band.logLength,failedBand,sum_image inj.injOn]
  rw [bad_length,← not_lt,ENNReal.ofReal_lt_ofReal_iff cap_pos,not_lt] at excess
  exact excess

/-- The left boundary of a record containing the right endpoint of
the gap is marked. It must therefore lie at or before the left endpoint. -/
theorem gap_mass {d : ℚ × ℚ} {L : Band} (hd : d ∈ failed J t e)
    (hL : Prints (gridTable J t e 1) L) :
    (∀ x ∈ Set.Icc ((d.1:ℝ)/X J t) ((d.2:ℝ)/X J t), selected J t e d.2 ⊆ L.primes x) ∧
    (m J t:ℝ)*log 2 + 32*log (m J t) ≤ (m J t:ℝ)*∑ p ∈ selected J t e d.2, dLog p := by
  constructor
  · rintro x ⟨l,r⟩
    intro p hp
    obtain ⟨hp,a,lo,up⟩ := (mem_selected p _).mp hp
    rw [endpoint_cast] at lo up
    have pp : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
    have hX : 0 < (X J t:ℝ) := Nat.cast_pos.mpr (X_pos ..)
    have left := (failed_clear hd hp a _ (Or.inl rfl)).resolve_right lo.not_ge
    have low : (2:ℝ)^(e a)*z J t a.val ≤ (d.1:ℝ)/X J t*p.val := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hX]
      exact (div_le_iff₀ pp).mp left
    have high : (d.2:ℝ)/X J t*p.val ≤ (2:ℝ)^(e a)*z J t (a.val+1) := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hX]
      exact (le_div_iff₀ pp).mp up
    rw [L.mem_primes,full hL]
    exact ⟨a,low.trans (mul_le_mul_of_nonneg_right l pp.le),
      (mul_le_mul_of_nonneg_right r pp.le).trans high⟩
  have no := (mem_failed.mp hd).2.2.2
  rw [pass_iff (m_pos ..),not_le] at no
  have hm : 0 < (m J t:ℝ) := Nat.cast_pos.mpr (m_pos ..)
  have bound := mul_le_mul_of_nonneg_left no.le hm.le
  rwa [mul_add,mul_div_cancel₀ _ hm.ne'] at bound

end
end RampWindow.Wide
