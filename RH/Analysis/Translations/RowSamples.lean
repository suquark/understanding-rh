import RH.Analysis.PrimeCounts.PrimeBound
import RH.IntegerTest.IntegerCut

/-! Pass the single Boolean comparison into the translated coefficient bound.
For each A, the scale is fixed before the band is chosen. -/
noncomputable section
open Filter Real
open ResidueGrowth ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk

theorem prime_once (all : ResidueGrowth.Grid.AllNatural) (u v : ℕ) : Grid.once u v = true := by
  unfold Grid.once Grid.finiteAt
  exact (Grid.exact_test _ _).mp (all (100000+u) (Nat.le_add_right ..) (v+1) (Nat.succ_pos _))

theorem prime_schedule (J A : ℕ) :
    base J A = q ^ start J A ∧ A ≤ base J A ∧ Round.roundCut q J A ≤ base J A :=
  ⟨rfl,(max_le_iff.mp (Grid.scale_ready J A).2).1,(Grid.scale_ready J A).2⟩

theorem primeBase_tendsto (J : ℕ) : Tendsto (base J) atTop atTop :=
  tendsto_atTop_mono (fun A => (prime_schedule J A).2.1) tendsto_id

theorem primeT_tendsto (J : ℕ) :
    Tendsto (fun A => log (Xval (base J A) (base J A ^ J))) atTop atTop :=
  (primeLog_tendsto J).comp (primeBase_tendsto J)

/-- The band is chosen after b, and may vary arbitrarily with A. -/
theorem prime_test_eventually (all : ResidueGrowth.Grid.AllNatural) (J : ℕ) (hJ : 100000 ≤ J)
    (α : ℝ) (hα : 256 ≤ α * (primeDelta J)^2) :
    ∀ᶠ A : ℕ in atTop,
    let b := base J A
    let m := b^J
    let T := log (Xval b m)
    ∀ H : Band, DilationGrid.Test b m A H → H.carrier ⊆ Set.Icc (1:ℝ) b →
    ∃ s ∈ DilationGrid.stations A q b m H, 0 ≤ log s ∧ log s ≤ log b ∧
      primeSum α (log q) (log s) ⌊α*T⌋₊ - log q ≤
        2 * exp (-primeKappa J * T) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), (primeBase_tendsto J).eventually
    (prime_bound_eventually q J (by decide) hJ α hα)] with A hA bound
  intro b m T H test hH
  have hb : 0 < b := hA.trans_le (prime_schedule J A).2.1
  have hm : b ≤ m := by
    simpa only [m,pow_one] using Nat.pow_le_pow_right hb (by omega : 1 ≤ J)
  exact bound A (Grid.scale_ready J A).2 H hH _ (Grid.outward hb hm q).2
    (Grid.pure (prime_once all) hJ hA test)

/-- A family of real intervals can be used directly. Each interval has log
length at least ρ, with ρ ≥ 4/A. Thinning preserves containment in [1,b]. -/
theorem prime_regular_eventually (all : ResidueGrowth.Grid.AllNatural) (J : ℕ) (hJ : 100000 ≤ J)
    (α : ℝ) (hα : 256 ≤ α * (primeDelta J)^2) :
    ∀ᶠ A : ℕ in atTop,
    let b := base J A
    let m := b^J
    let T := log (Xval b m)
    ∀ ρ : ℝ, 4/(A:ℝ) ≤ ρ → ∀ H : Band, RegularH b m ρ H →
    (∀ s ∈ H.carrier, 1 ≤ s) →
    ∃ s ∈ DilationGrid.stations A q b m H, 0 ≤ log s ∧ log s ≤ log b ∧
      primeSum α (log q) (log s) ⌊α*T⌋₊ - log q ≤
        2 * exp (-primeKappa J * T) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),prime_test_eventually all J hJ α hα]
    with A hA bound
  intro b m T ρ hρ H reg one
  have hb : 0 < b := hA.trans_le (prime_schedule J A).2.1
  have hm : 2 ≤ m := (Grid.scale_ready J A).1.trans
    (by simpa only [m,pow_one] using Nat.pow_le_pow_right hb (by omega : 1 ≤ J))
  obtain ⟨G,test,sub,_⟩ := DilationGrid.thin hb hm hA hρ reg
  obtain ⟨s,hs,rest⟩ := bound G test (fun s h =>
    ⟨one s (sub h),(reg.subset (sub h)).2⟩)
  exact ⟨s,⟨sub hs.1,hs.2⟩,rest⟩

/-- If all log coordinates in a chosen band obey P, the same arithmetic
sample obeys P. No condition on P is used in the arithmetic argument. -/
theorem prime_select_sequence (all : ResidueGrowth.Grid.AllNatural) (J : ℕ) (hJ : 100000 ≤ J)
    (α : ℝ) (hα : 256 ≤ α * (primeDelta J)^2)
    (P : ℕ → ℝ → Prop)
    (bands : ∀ᶠ A : ℕ in atTop,
      let b := base J A
      ∃ H : Band, RegularH b (b^J) (4/(A:ℝ)) H ∧
        ∀ s ∈ H.carrier, 1 ≤ s ∧ P A (log s)) :
    ∃ u : ℕ → ℝ, ∀ᶠ A : ℕ in atTop,
      let b := base J A
      let T := log (Xval b (b^J))
      0 ≤ u A ∧ u A ≤ log b ∧ P A (u A) ∧
      primeSum α (log q) (u A) ⌊α*T⌋₊ - log q ≤
        2 * exp (-primeKappa J * T) := by
  classical
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (bands.and (prime_regular_eventually all J hJ α hα))
  have select (A : ℕ) (hA : a ≤ A) :
      let b := base J A
      let T := log (Xval b (b^J))
      ∃ x : ℝ, 0 ≤ x ∧ x ≤ log b ∧ P A x ∧
        primeSum α (log q) x ⌊α*T⌋₊ - log q ≤
          2 * exp (-primeKappa J * T) := by
    obtain ⟨⟨H,hH,good⟩,bound⟩ := ha A hA
    obtain ⟨s,hs,lo,hi,small⟩ := bound _ le_rfl H hH (fun s h => (good s h).1)
    exact ⟨log s,lo,hi,(good s hs.1).2,small⟩
  refine ⟨fun A => if h : a ≤ A then (select A h).choose else 0,?_⟩
  filter_upwards [eventually_ge_atTop a] with A hA
  simpa only [dite_eq_left hA] using (select A hA).choose_spec

end Disk
