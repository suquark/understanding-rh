module
public import RH.Supplement.Tables.IceArray
import Mathlib.Tactic.Linarith

/-! Ordinary sums only need the binary maximum estimate. Its two
linear alternatives use the same tensor names as the other requests. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent.Named RationalRead

namespace Add

variable {p : ℕ} [Fact p.Prime] (c : RawCode)
    (a b : Fin c.n → ℤ) (d : ℕ)

def plus (p : ℕ) [Fact p.Prime] : Request p :=
  let test := fun t => Test.le (line c p (a+b)) ((line c p t).plus (.const (cost c d)))
  (test a).either (test b)

theorem plus_ok (x : Reading ⊕ Lift p → ℝ) (δ : ℝ) :
    (plus c a b d p).holds δ x ↔
    (line c p (a+b)).eval x ≤ max ((line c p a).eval x) ((line c p b).eval x)
      + (cost c d).val + δ := by
  rw [plus,Test.holds,Test.le_ok,Test.le_ok,← max_add_add_right,← max_add_add_right,le_max_iff]
  simp only [Lin.eval,sub_le_iff_le_add,add_comm δ]

variable {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod p))

theorem addition (u v : Fin c.n → ZMod p) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in G, amount c J z (u+v) ≤ max (amount c J z u) (amount c J z v)
      + (cost c d).val + δ := by
  let s := RationalRead.sites (points c)
  have hs : s.Nonempty := (points_ok c).1.image _
  have sub : (c.layout.map Survey.site).supp ⊆ s :=
    RationalRead.support_ok (points_ok c).2
  have nn : 0 ≤ (cost c d).val := (mul_nonneg (J.laws.nn s hs)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans (cost_spec c d).1
  by_cases hu : u = 0
  · rw [hu,zero_add]
    exact Eventually.of_forall fun z => (le_max_right ..).trans
      ((le_add_of_nonneg_right nn).trans (le_add_of_nonneg_right hd.le))
  by_cases hv : v = 0
  · rw [hv,add_zero]
    exact Eventually.of_forall fun z => (le_max_left ..).trans
      ((le_add_of_nonneg_right nn).trans (le_add_of_nonneg_right hd.le))
  by_cases ht : u+v = 0
  · filter_upwards [J.nn (Live.of (c.layout.map Survey.site) u hu)] with z h
    rw [amount,dite_eq_right (not_not.mpr ht),amount,dite_eq_left hu]
    exact (h.trans (le_max_left ..)).trans
      ((le_add_of_nonneg_right nn).trans (le_add_of_nonneg_right hd.le))
  have law := SumRow.intro (W:=Flat.width) s hs (c.layout.map Survey.site) sub u v hu hv ht
  filter_upwards [J.exact.sum law hd] with z e
  rw [amount,dite_eq_left ht,amount,dite_eq_left hu,amount,dite_eq_left hv]
  exact e.trans (add_le_add_left (add_le_add_right (cost_spec c d).1 _) _)

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod p}
    (w : ℚ ≃+* K) (D : Paired Z j ρ G)

theorem valid : Admitted (plus c a b d p) w D := by
  intro δ hd
  filter_upwards [addition c d D.sheet (reduce c p a) (reduce c p b) hd] with z e
  rw [plus_ok,evaluated,evaluated,evaluated]
  have h : reduce c p (a+b) = reduce c p a + reduce c p b := by
    funext i
    simp [reduce]
  rw [h]
  exact e

attribute [local instance] Work.nf
theorem real_prime (p : Nat.Primes) : Work.trueFor p (plus c a b d p.val) :=
  valid c a b d identify (Work.reference p)

end Add
end ExactPrice.Residue.Room
end
