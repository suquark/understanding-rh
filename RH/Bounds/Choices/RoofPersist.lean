module
public import RH.Bounds.Choices.RoofSearch

/-! Extend the same accepted lower table to every longer ground prefix.
The list of rows and the pool of residue candidates stay fixed. The
actual maximizing row is free to change when the prices change. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures.Peak
open RationalOnly Issue Residue CommonRow

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

theorem prefix_fits {M N : ℕ} (le : M ≤ N) {y} (h : fits w (prefixAt N) y) :
    fits w (prefixAt M) y := by
  unfold fits at *
  simp only [Test.rename_ok,sheet,Test.holds,Test.all_ok,Issue.series,requests,
    prefixAt,Issue.panelsThrough] at h ⊢
  constructor
  · intro r mem
    apply h.1 r
    obtain ⟨a,ha,ra⟩ := List.mem_filterMap.mp mem
    obtain ⟨i,hi,ia⟩ := List.mem_filterMap.mp ha
    exact List.mem_filterMap.mpr ⟨a,List.mem_filterMap.mpr
      ⟨i,List.mem_range.mpr ((List.mem_range.mp hi).trans_le le),ia⟩,ra⟩
  · intro r mem
    apply h.2 r
    obtain ⟨a,ha,ra⟩ := List.mem_map.mp mem
    obtain ⟨i,hi,ia⟩ := List.mem_filterMap.mp ha
    exact List.mem_map.mpr ⟨a,List.mem_filterMap.mpr
      ⟨i,List.mem_range.mpr ((List.mem_range.mp hi).trans_le le),ia⟩,ra⟩

include w in
theorem exclude_later {M N : ℕ} (le : M ≤ N) {t : Test Reading}
    (h : exclude t (prefixAt M) = true) : exclude t (prefixAt N) = true := by
  rw [exclude_iff w] at h ⊢
  exact fun y hy => h y (prefix_fits w le hy)

include w in
theorem later {P : Plan} {jobs : ℕ → Demand} {k B M N : ℕ}
    (le : M ≤ N) (h : certify P k B M jobs = true) :
    certify P k B N jobs = true := by
  simp only [certify,Bool.and_eq_true,barred,Demand.trial,Together.check,List.all_eq_true,
    Sweep.acceptsWith] at h ⊢
  exact ⟨⟨h.1.1,exclude_later w le h.1.2⟩,
    fun p hp s hs => exclude_later w le (h.2 p hp s hs)⟩

theorem fixed_persistent (P : Plan) (jobs : ℕ → Demand)
    {K : Subfield ℂ} [NumberField K] [PrimeBase K] (w : ℚ ≃+* K)
    (Z : Kit K) (seed : Z.Seed) (funded : PanelFunded Z)
    (k floor : ℕ) (apart : Separated P) (ok : Fixed P jobs k)
    (N : ℕ) (hN : (selectPair P jobs k floor ok).unpair.2 ≤ N) :
    ∃ l f, inspect P jobs k (selectPair P jobs k floor ok).unpair.1 N =
      some (l,.high f,true) := by
  let u := selectPair P jobs k floor ok
  have cert := later w hN (selected_pair P jobs k floor ok).2.1
  rw [certify,Bool.and_eq_true,barred,Bool.and_eq_true] at cert
  obtain ⟨l,f,h⟩ := reaches P k u.unpair.1 N w Z seed funded apart cert.1.2
  have pay := Demand.tally_ok w cert.2 (actual P k u.unpair.1 N h).1
  exact ⟨l,f,(inspect_iff ..).mpr ⟨h,pay⟩⟩

end ExactPrice.Temperatures.Peak
end
