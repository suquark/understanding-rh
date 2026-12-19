import RH.Primes.Grid.GrowthChoice
import RH.Primes.Rounding.CodeCut

/-! Every integer shift vector at a legal scale gives a regular band
and its trimmed core.  No regularity filter on real intervals is needed. -/
namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Restart ExactBands Round

def width (b m : ℕ) := m^2*b^104

theorem rows_ok {q b m J A t : ℕ} (hq : 1 < q) (hJ : 100000 ≤ J)
    (hb : b = q^t) (hm : m = b^J) (cut : roundCut q J A ≤ b)
    (z : Fin (width b m) → Fin (2*t)) :
    ∃ L I, coded q b m L I ∧ Prints (rows q m z).1 L ∧ Prints (rows q m z).2 I := by
  subst m
  obtain ⟨_,_,fit,_,hD,hM,hgap,_⟩ := fits_at hq hJ cut
  have hp : 1 < (q:ℝ) := by exact_mod_cast hq
  have npos : 0 < width b (b^J) := by unfold width; exact_mod_cast fit.n_pos
  obtain ⟨g,hg⟩ := code_mesh hp npos hD hM hgap
  have hz := (ShiftTable.valid_iff g hb).mp (shift_valid z)
  have size : width b (b^J) ≤ (b^J)^100 := by unfold width; exact_mod_cast fit.count
  obtain ⟨L,I,reg,left,right,_⟩ := g.rationalCells (zero_lt_one.trans fit.one_lt)
    (zero_lt_one.trans hp) hz size fit.trim_pos fit.small fit.buffer fit.loss
  refine ⟨L,I,⟨reg,g,shift z,hg,hz,left,right⟩,?_,?_⟩
  · exact row_eq hq hg z 1 (by simpa only [Rat.cast_one] using left)
  · exact row_eq hq hg z (1+1/(↑(b^J):ℚ)^32) (by push_cast at right ⊢; exact right)

end ResidueGrowth.Grid
