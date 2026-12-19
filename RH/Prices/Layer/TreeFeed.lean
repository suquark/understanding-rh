module
public import RH.Prices.Market.RowTrade
public import RH.Prices.Layer.TreeGood
public import RH.Prices.Market.RowReplay

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock


open Cube
open Finset
variable {K S ι : Type} [Field K] [Fintype ι] [Nonempty ι]
local notation "Trial" => Cube.Checked.HeldCase

/-- Explicit coarse and fine choices from finite tables and a real cutoff bound. -/
lemma from_tables (c : Trial K ι) (cert : Holds c) (w : ℕ)
    (rep : ∀ W ∈ c.L, ∃ R : Raw K ι, R.obj = W ∧ Tensor.bits R.X ≤ w) (m : ℕ) (hm : c.cutoff (c.multiplier w) ≤ m) (t : ℕ) :
    ∀ [Finite S] (k : S → ι) (H : ℝ), (∑ i ∈ (Set.finite_range k).toFinset, dist (c.v i) 0) + 1/8 ≤ H →
    1 ≤ w → ∀ (T : Obj K S) (L : Finset (Obj K S × ℝ)),
    c.T = Obj.map k T → (∀ x ∈ L, ∃ y ∈ c.Q, y.1 = Obj.map k x.1 ∧ y.2+H ≤ x.2) →
    let r := nextBatch m
    let b := fine r t
    t < N r b ∧ N r b ≤ 2 * max r.side t ∧
      Good (c.outline r) c.γ T L ((device K ι r b).retag k) := by
  intro _ k H hh hw T L same paid r b
  have big : c.cutoff (c.multiplier w) ≤ (r.n:ℝ) :=
    hm.trans (by exact_mod_cast nextBatch_ge m)
  have plan := plan_of_cutoff (rates_of_tables c w rep) r big
  have one : 1 ≤ c.multiplier w := (show (1:ℝ) ≤ w by exact_mod_cast hw).trans (le_max_left ..)
  exact ⟨(fine_size r t).1,(fine_size r t).2,
    plan.assemble cert b k H hh (ShortFit.Stock.axis_budget one big) T L same paid⟩

open TensorHeight
open TensorHeight.Checked (sheetRows sheet)
variable {I X : Type} [NumberField K] [TensorHeight.Rows K]

variable [Fintype I] [Nonempty I]
variable [Finite S] [Fintype X] {L : Layout S X} {z : X → K}

/- Semantically validate one new pair from earlier checked comparisons,
without supplying a price on the plane. All finite local assumptions and
the arbitrary change of sites agree with the ordinary RH application. -/
set_option maxHeartbeats 950000 in
theorem feed
    (c : Cube.Checked.HeldCase K I) (cert : Holds c) (k : S → I)
    {j M N : ℕ} {D : ℝ} (charge : c.γ = j) (same : c.T = Obj.map k (Raw.of L z).obj)
    (hn : (Raw.of L z).obj ≠ 0) (hz : IntegralEntries z)
    {u : LocalIndex K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r)
    (hh : (∑ i ∈ (Set.finite_range k).toFinset, dist (c.v i) 0) + 1/8 ≤ D)
    (e : LocalIndex K → X → K)
    (split : ∀ t, LocalBound t (e t) (u t - 1 - M) ∧ LocalBound t (z-e t) (u t - 1 + N))
    (paid : ∀ x ∈ quotes L z e j r M N,
      ∃ y ∈ c.Q, y.1 = Obj.map k x.1 ∧ y.2+D ≤ x.2)
    (size : ℕ) (hs : 1 ≤ size) (rep : ∀ W ∈ c.L, ∃ R : Raw K I, R.obj = W ∧ Tensor.bits R.X ≤ size)
    (m : ℕ) (big : c.cutoff (c.multiplier size) ≤ m)
    :
    let p := sheet (c.outline (nextBatch m)) j
    Menu.R p.1 p.2 := by
  let sale := quote_sale (j:=j) hn hz hu hr e split
  have star : ShortFit.Stock.Star (c.outline (nextBatch m)) := by
    let r := nextBatch m
    let i := Classical.arbitrary I
    refine ⟨far r i, fun x => ?_⟩
    exact List.mem_map.mpr ⟨(x,.inl i),Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  refine trade sale (boundary _ star j) ?_
  intro t
  obtain ⟨a,_,g⟩ := from_tables c cert size rep m big t k D hh hs sale.tile sale.tests same paid
  rw [charge] at g
  exact ⟨_,a,g⟩

end FiniteStock
