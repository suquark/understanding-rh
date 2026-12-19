module
public import RH.Prices.Height.Spec
public import RH.Prices.Rules.Arch
public import RH.Tensor.Scalars.Value

/-! The input table is an ordinary integer table. The correction tables
are allowed to have entries in the auxiliary number field. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open IsDedekindDomain HeightCount
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X]

def IntegerEntry (x : K) := ∃ z : ℤ, x = z

omit [NumberField K] in
lemma IntegerEntry.integral {x : K} (h : IntegerEntry x) : IsIntegral ℤ x := by
  obtain ⟨z,rfl⟩ := h
  exact isIntegral_intCast z

omit [NumberField K] in
lemma IntegerEntry.bounded {u : AbsoluteValue K ℝ} (hu : IsNonarchimedean u)
    {x : K} (h : IntegerEntry x) : u x ≤ 1 := by
  obtain ⟨a,rfl⟩ := h
  exact hu.apply_intCast_le_one (by simp) (map_one u) (map_neg_eq_map u)

omit [NumberField K] [Finite X] in
lemma IntegerEntry.power {T : X → K} (z : X → ℤ) (hz : ∀ i, T i = z i)
    {n : ℕ} (x : Fin n → X) : IntegerEntry (tpow T n x) := by
  refine ⟨∏ i, z (x i), ?_⟩
  simp only [tpow,tpi,hz,Int.cast_prod]

namespace Charges
def mass (T : X → ℤ) : ℕ := ∑ᶠ x, (T x).natAbs ^ 2

omit [NumberField K] in
lemma arch_mass {T : X → K} (z : X → ℤ) (eq : ∀ x, T x = z x) (v : InfinitePlace K) :
    Price.archEu v T = √(mass z : ℝ) := by
  let := Fintype.ofFinite X
  simp only [Price.archEu,eq,InfinitePlace.map_intCast,mass,finsum_eq_sum_of_fintype,Nat.cast_sum,
    Nat.cast_pow,Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs]

end Charges

end OAI.NumberTheory.ExtendedRiemannHypothesis
