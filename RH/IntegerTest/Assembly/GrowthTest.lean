import RH.Primes.Bands.FrobAPI
import RH.Analysis.Windows.Dirichlet
import RH.Primes.Grid.GridBands
import RH.Primes.Intervals.DilationHit
import RH.Primes.Rounding.Proof

/-! A test uses one common band of primes and several possible dilations.
The two alternatives will be proved in separate modules. -/
noncomputable section
namespace ResidueGrowth
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Real Finset

/-- Prime p contributes (p−1) log p / p² precisely when s p / X belongs to I.
The arithmetic argument computes this finite sum as one logarithm. -/
def growth (I : Band) (X s : ℝ) := I.weight (s/X) dLog

theorem growth_mono {I : Band} {X r s : ℝ}
    (h : I.primes (r/X) ⊆ I.primes (s/X)) : growth I X r ≤ growth I X s := by
  unfold growth Band.weight
  apply sum_le_sum_of_subset_of_nonneg h
  exact fun p _ _ => (dLog_pos p).le

/-- The scale b is fixed for every (J,A) before one chooses a band.
The secondary scale is m=b^J. -/
def Ready (q : ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ J, 100000 ≤ J → ∀ A, 0 < A → 2 ≤ B J A ∧ Round.roundCut q J A ≤ B J A

def coded (q b m : ℕ) (L I : Band) : Prop :=
  RegularL b m q L I ∧ Round.Mesh.Coded b q (m^2*b^104) (m^4) (1/(m:ℝ)^32) L I

def limitAt (q b m : ℕ) : ℝ := log q + (b:ℝ)/m

/-- No choice of a common interval pattern can force excess at all stations. -/
def Small (q : ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ J, 100000 ≤ J → ∀ A, 0 < A →
    let b := B J A
    let m := b^J
    ∀ H, DilationGrid.Test b m A H →
      ∀ L I, coded q b m L I →
        ∃ s ∈ DilationGrid.stations A q b m H,
          growth I (Xval b m) s ≤ limitAt q b m

end ResidueGrowth
