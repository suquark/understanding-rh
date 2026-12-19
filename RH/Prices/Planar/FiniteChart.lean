module
public import RH.Prices.Planar.Routes
public import RH.Prices.Local.ApproxChart
public import Mathlib.Tactic.Module

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Filter Set
open scoped Classical
noncomputable section

namespace FiniteRoutes

/-- The same finite tests can be imposed on every prescribed list of
segments. The price table may depend on that list and on the precision. -/
structure Chart {Ω : Type*} (F : Filter Ω) (d : Ω → Distance V) (M : ℝ) : Prop where
  one : 1 ≤ M
  routes : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in F, Routes (d p) ε
  bound : ∀ ⦃a b : V⦄, a ∈ U → b ∈ U → ∀ᶠ p in F, d p a b ≤ M
  parallel : ∀ ⦃a b c e : V⦄, a ∈ U → b ∈ U → c ∈ U → e ∈ U →
    ∀ ⦃t : ℝ⦄, t ∈ Icc 0 1 → b-a = t • (e-c) →
      ∀ᶠ p in F, d p a b ≤ t*d p c e

namespace Chart
variable {Ω : Type*} {F : Filter Ω} {d : Ω → Distance V} {M : ℝ}
  (chart : Chart F d M)
  {a b c e : V} {t : ℝ}

include chart

lemma pseudo : ∀ᶠ p in F, IsPseudo (d p) :=
  (chart.routes 1 zero_lt_one).mono fun _ h => h.toIsPseudo

/-- Compare with the first part of the long segment in both directions.
Its complementary part can cost at most the remaining fraction. -/
lemma scaled (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (he : e ∈ U)
    (ht : t ∈ Icc (0:ℝ) 1) (eq : b-a = t • (e-c)) :
    ∀ᶠ p in F, d p a b = t*d p c e := by
  have middle := inside hc he ht
  have start := chart.parallel hc middle ha hb ⟨zero_le_one,le_rfl⟩
    (by rw [one_smul,eq]; unfold mix; module)
  have rest := chart.parallel middle he hc he (t:=1-t)
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ (by unfold mix; module)
  filter_upwards [chart.pseudo,chart.parallel ha hb hc he ht eq,start,rest]
    with p metric top first last
  exact le_antisymm top (by linarith only [metric.triangle c (mix t c e) e,first,last])

end Chart
end FiniteRoutes
