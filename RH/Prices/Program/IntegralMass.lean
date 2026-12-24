module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Spec
public import RH.Tensor.Scalars.Value

/-! The input table has integer entries. Its ordinary mass is the
sum of their absolute values. -/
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
/-- The sum of absolute values of the entries. For a binary image any one
coordinate is a sum over a subset of these entries. -/
def mass (T : X → ℤ) : ℕ := ∑ᶠ x, (T x).natAbs

omit [NumberField K] in
lemma mass_pos {T : X → K} (z : X → ℤ) (eq : ∀ x, T x = z x) (h : T ≠ 0) :
    0 < mass z := by
  let := Fintype.ofFinite X
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have nz : z i ≠ 0 := by
    intro hh
    simp [eq i, hh] at hi
  rw [mass, finsum_eq_sum_of_fintype]
  exact (Int.natAbs_pos.mpr nz).trans_le
    (Finset.single_le_sum (f:=fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end Charges

end OAI.NumberTheory.ExtendedRiemannHypothesis
