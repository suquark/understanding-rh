module
public import RH.Coefficients.Weights.FireSelections
public import RH.Coefficients.Wires.HeatCook

/-! The same price row evaluates every term of a finite sum. No choice
of a maximizing degree is required to work on all rows. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open Filter Real
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {Ω : Type*} {G : Filter Ω}

namespace Panel
/-- A single rate on each price row. -/
def reading (G : Filter Ω) : (Ω → ℝ) →+ Panel G where
  toFun f := showRows G fun _ : Unit => f
  map_zero' := rfl
  map_add' f g := by
    rw [add_rows]
    exact eq_reindex (Equiv.prodPUnit Unit).symm (fun _ => Eventually.of_forall fun _ => rfl)

lemma reading_eq {f g : Ω → ℝ} (h : ∀ᶠ u in G, f u = g u) :
    reading G f = reading G g := eq_reindex (Equiv.refl Unit) (fun _ => h)

lemma reading_bound {f g : Ω → ℝ} (h : reading G f ≤ reading G g)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ u in G, f u ≤ g u + ε := by
  change Costs G (fun _ : Unit => f) (fun _ : Unit => g) 0 at h
  obtain ⟨s,hs⟩ := h () ε he
  filter_upwards [hs] with u ⟨_,_,le⟩
  simpa only [add_zero] using le

end Panel

namespace BoseInsertion.Cook
open Bose Panel Graded.Word
variable {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R : Type} [CommRing R]
  (S : Cook R K G v₀) {I J : Type}

def rateAt (d : Pair) (u : Ω) :=
  wireValue (S.P.length u 0 d.site) (d.b / S.t)

/-- All three hypotheses of the extrusion theorem follow from the
single-wire model and doubling of one prescribed displacement. -/
def intrinsic : S.WireRule where
  quote d := reading G (S.rateAt d)
  wire := S.wire_rows _ S.P.variableWire
  double d _ := by
    rw [← map_add]
    apply reading_eq
    filter_upwards [S.P.length_double d.site] with u h
    simp only [Pi.add_apply,rateAt,Pair.add_site,Pair.add_b,h,← two_mul]
    rw [mul_div_assoc,wireValue_mul _ _ (by norm_num : (0:ℝ) < 2)]
  bound := S.wire_bounded _ S.P.variableWire

lemma scalar_finite [Finite I] (c : Pair) (a : I → Pair) (ha : ∀ i, Below (a i) c) :
    Bounded (S.scalar c a) :=
  S.scalar_finite_by S.intrinsic.bound c a ha

lemma cost_finite {Y : Type} [Fintype Y] [Finite I]
    {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : Bounded (S.cost r a A) :=
  S.cost_finite_by S.intrinsic.bound ha

lemma from_sums [Fintype I] [Fintype J] (a : I → Pair) (b : J → Pair)
    (h : (∑ i, S.intrinsic.quote (a i)) ≤ ∑ j, S.intrinsic.quote (b j)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
      (∑ i, S.rateAt (a i) u) ≤ (∑ j, S.rateAt (b j) u) + ε := by
  change (∑ i, reading G (S.rateAt (a i))) ≤ ∑ j, reading G (S.rateAt (b j)) at h
  rw [← map_sum,← map_sum] at h
  simpa only [Finset.sum_apply] using reading_bound h

/-- This route only moves to a lower score at an unchanged site. -/
theorem compare_subsets (unit : S.t = 1) :
    SubsetLaw G (fun u v => S.P.length u 0 v) := by
  intro I J _ _ a b ha hb cover
  have h := S.from_sums a b (S.compare_selections S.intrinsic a b ha hb cover)
  simpa only [rateAt,unit,div_one] using h

end BoseInsertion.Cook

namespace PriceDescent.Window.Family
open BoseInsertion
variable {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
    (P : Family G v₀ (id : Plane → Plane))

def integerModel (hnv : IsNonarchimedean v₀) : Cook ℤ K G v₀ :=
  ⟨P,Int.castRingHom K,hnv,fun i => hnv.apply_intCast_le_one (by simp) (map_one v₀)
    v₀.map_neg,1,zero_lt_one⟩

theorem subset_law (hnv : IsNonarchimedean v₀) :
    SubsetLaw G (fun u v => P.length u 0 v) :=
  (P.integerModel hnv).compare_subsets rfl

end PriceDescent.Window.Family
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
