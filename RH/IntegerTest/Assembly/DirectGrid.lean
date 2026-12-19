import RH.Digits.Slot.RawBridge
import RH.Primes.Grid.GrowthDeck
import RH.Primes.Intervals.RationalWindow
import RH.Analysis.Windows.RationalBound


noncomputable section
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

def Within {j A : ℕ} (idx : Grid.Cases j A) : Prop :=
  Grid.result A q idx.val ∈ Grid.stationsFor A q (base j A) (length j A) idx.val.1 ∧
    (Grid.amount A q idx.val).val < limitAt q (base j A) (length j A)

open DilationGrid Restart ExactBands
variable {j A p : ℕ} {H L I : Band}

/-- Every admissible pair of integer tables supplies the same mathematical scale
to the two arguments. The choice of station is not used to build it. -/
def row_scale (hj : 100000 ≤ j) (ha : 0 < A) (hp : p = q)
    (test : Test (base j A) (length j A) A H)
    (code : coded p (base j A) (length j A) L I) : Scale p (parameters hj ha) := by
  have hb := (Grid.scale_ready j A).1
  have hm : 2 ≤ length j A := hb.trans (Nat.le_self_pow (by omega : j ≠ 0) _)
  exact ⟨_,_,start j A*j,hb,rfl,by rw [hp,pow_mul]; rfl,L,I,H,code.1,test.regular hm ha⟩

/-- A single failed strict comparison bounds the weight at every real dilation.
No conclusion about the finite lower certificate enters the argument. -/
theorem station_excess (idx : Grid.Cases j A) (hp : p = q)
    (test : Test (base j A) (length j A) A H)
    (code : coded p (base j A) (length j A) L I)
    (hh : Prints idx.val.1 H) (hi : Prints (rows p (length j A) idx.val.2).2 I)
    (bad : ¬ Within idx) :
    BandExcess (base j A) (length j A) p H I (Module.finrank ℚ ℚ) dLog := by
  subst p
  have bpos : 0 < base j A := (by decide : 0 < 2).trans_le (Grid.scale_ready j A).1
  intro a inH
  by_contra! low
  apply bad
  rw [Module.finrank_self,Nat.cast_one,div_one] at low
  have bound : growth I (Xval (base j A) (length j A)) a <
      limitAt q (base j A) (length j A) := low
  obtain ⟨r,hr,hsub⟩ := hit (by decide : 1 < q)
    (show base j A = q ^ start j A from rfl) (pow_pos bpos j) test code.1 code.2 inH
  have good := Grid.station_ok hh hi hr
  refine ⟨(Grid.stationsFor_ok _ _ _ _ hh _).mpr good.1,?_⟩
  exact (Grid.quote_ok (base j A) (length j A) hi (Grid.result A q idx.val)).trans_lt
    (good.2.trans_lt ((growth_mono hsub).trans_lt bound))

end ResidueGrowth.Ordinary
end
