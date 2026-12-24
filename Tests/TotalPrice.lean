module
public import RH.Prices.WireGrid.Order.FlowSingle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Check the whole list of retained bounds, the strict reserve, and
the shared row for all tasks, including distinct tasks on one target. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open GridApprox Book Schedule Tensor.Tropical.Units OneTarget FinitePrice
open Certified.Watch FiniteStock
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet.Coupling.Audit
variable {K : Type} [Field K]

open WireCharge WireTicket

/-- One blocked output, with all retained columns included. -/
theorem one_exclusion {T : Obj K Plane} {E : Finset (Obj K Plane × ℝ)} {c : ℝ}
    (nz : T ≠ 0) (live : ∀ z ∈ E, z.1 ≠ 0)
    (bad : ¬ Compatible (basic (allowedKit K)) (insert (T,c) E)) (S : Finset Plane) :
    ∃ d : Sites (1 : Obj K Plane), S ⊆ d.P ∧
      ∃ (b : Flow.Test K d.SlotOf) (η : ℝ), 0 < η ∧
        Cert (Flow.lhs b.list) (Flow.rhs b.list) ∧
        ∀ p : Menu K d.SlotOf → ℝ, b.Pass p →
          (∀ i j, |p (edgeQuery K i j) - dist (d.X i) (d.X j)| ≤ η) →
          (∀ y ∈ insert (T,c) E, ∀ h,
            p (Menu.single (Obj.map d.index y.1) h) ≤ y.2 + η) → False := by
  refine blocked _ ?_ (not_frequently.mp bad) S
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|old
  · exact nz
  exact live _ old

theorem combined_cost [NumberField K] [TensorHeight.Rows K] :
    WireCharge.Single (allowedKit K) := Flow.single

variable {I : Type} [Fintype I] (Z : Kit K)
def FitsUp (η x : ℝ) (j : ℕ) := x ≤ j*η ∧ j*η < x+η

lemma fit_up {η x : ℝ} (he : 0 < η) (hx : 0 ≤ x) :
    FitsUp η x ⌈x/η⌉₊ := by
  refine ⟨(div_le_iff₀ he).mp (Nat.le_ceil _),?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx he.le)) he
  rwa [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at h

/-- The requests for every rejected rounding can all be posted before
the common row is seen. Auxiliary letters need no individual lower test. -/
theorem round_letters (Y : I → Obj K Plane) {η : ℝ} (he : 0 < η)
    {P : (Obj K Plane → ℝ) → Prop}
    (on_grid : ∀ c : I → ℕ, ∀ᶠ p in basic Z, (∀ i, FitsUp η (p (Y i)) (c i)) → P p) :
    ∀ᶠ p in basic Z, P p := by
  let J (i : I) := ⌈cap (Y i)/η⌉₊
  have all := eventually_all.mpr (fun t : ∀ i, Fin (J i + 1) =>
    on_grid (fun i => (t i).val))
  filter_upwards [all,positive Z,eventually_all.mpr (fun i => bounded Z (Y i))] with p read nn bound
  let t : ∀ i, Fin (J i + 1) := fun i => ⟨⌈p (Y i)/η⌉₊,
    Nat.lt_succ_of_le (Nat.ceil_mono (div_le_div_of_nonneg_right (bound i) he.le))⟩
  exact read t (fun i => fit_up he (nn _))

/-- The chosen vector of integers is in the finite box obtained from the
movement bound. The same grid works for every further finite request. -/
theorem simultaneous (seed : Z.Seed) (A : Finset (Obj K Plane))
    (T : I → Obj K Plane) (hit : ∀ i, T i ∈ A)
    {η : ℝ} (he : 0 < η) (P : I → (Obj K Plane → ℝ) → Prop)
    (step : ∀ i (j : Obj K Plane → ℕ), Compatible (basic Z) (grid A η j) →
      ¬ Compatible (basic Z) (insert (T i,(j (T i):ℝ)*η-η) (grid A η j)) →
      ∀ᶠ p in basic Z, Holds (grid A η j) p → FitsUp η (p (T i)) (j (T i)) → P i p) :
    ∃ j, Minimum (basic Z) A η j ∧ (∀ x ∈ A, j x ≤ ⌈cap x/η⌉₊) ∧
      ∃ᶠ p in basic Z, (∀ x ∈ A, FitsUp η (p x) (j x)) ∧ ∀ i, P i p := by
  have := live Z seed
  obtain ⟨j,min⟩ := minimum_exists (fun x => ⟨_,bounded Z x⟩) A he
  have cut := (eventually_all_finset A).mpr fun x hx =>
    not_frequently.mp (min.reject he (positive Z) hx)
  have yes := eventually_all.mpr fun i =>
    step i j min.1 (min.reject he (positive Z) (hit i))
  have together : ∃ᶠ p in basic Z, (∀ x ∈ A, FitsUp η (p x) (j x)) ∧ ∀ i, P i p := by
    refine (Frequently.and_eventually min.1 (cut.and yes)).mono ?_
    rintro p ⟨ok,out,all⟩
    have fit (x) (hx : x ∈ A) : FitsUp η (p x) (j x) := by
      refine ⟨grid_iff.mp ok _ hx,?_⟩
      by_contra! small
      apply out x hx
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|prior
      · exact le_sub_iff_add_le.mpr small
      exact ok _ prior
    exact ⟨fit,fun i => all i ok (fit _ (hit i))⟩
  refine ⟨j,min,?_,together⟩
  intro x hx
  obtain ⟨p,⟨fit,_⟩,le⟩ := (together.and_eventually (bounded Z x)).exists
  have up : cap x ≤ (⌈cap x / η⌉₊:ℝ)*η := (div_le_iff₀ he).mp (Nat.le_ceil _)
  by_contra! lt
  have lo : (⌈cap x / η⌉₊:ℝ)+1 ≤ (j x:ℝ) := by exact_mod_cast Nat.succ_le_of_lt lt
  linarith only [le,up,(fit x hx).2,mul_le_mul_of_nonneg_right lo he.le]

end Certified.Kit.LocalSheet.Coupling.Audit
end

open Certified.Kit.LocalSheet.Coupling.Audit
#print axioms one_exclusion
#print axioms combined_cost
#print axioms round_letters
#print axioms simultaneous
