module
public import RH.Prices.Places.Sampling.JIncome
import all RH.Prices.Places.Sampling.JIncome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read the weighted integer mass of a sector before issuing any task.
The same estimate applies with or without the long rows. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Real NumberField
open ExactPrice ExactPrice.Names
open Certified.RationalRead.LocalBound.FiniteDemand
open Certified.RationalRead
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe

open Window Activation Graded
variable {K : Subfield ℂ}
  {L X I : Type} [Finite L] [Finite X] [Finite I]

/-- One weighted sum per copy controls every sector. Its exponential is
constant on degree words of total d because the budget is additive. -/
theorem mass_bound (i : ℚ →+* K) (s : Finset Nat.Primes)
    (a : L → Deg X I → 𝓞 ℚ) (M τ : ℝ) (hτ : 0 < τ)
    (A : Graded K L X I) (cn : A.coeff = fun l d => i (a l d))
    (bp : ↥s → Deg X I →+ ℝ) (C : ℝ)
    (hs : ∀ (v : InfinitePlace ℚ) (u : Finset (L × Deg X I)),
      ∑ x ∈ u, v (a x.1 x.2) * exp ((M*A.score x.2 - ∑ p, bp p x.2)/τ) ≤ exp C)
    (n : ℕ) (d : Deg X I) (ne : A.sector n d ≠ 0)
    : τ*log (Charges.mass (sector i a A cn n d ne).z) ≤
      τ*(n*C) + (∑ p, bp p d) - M*A.score d := by
  let budget : Deg X I →+ ℝ :=
    { toFun := fun e => ((∑ p, bp p e) - M*A.score e)/τ
      map_zero' := by simp
      map_add' := by
        intro e f
        simp only [map_add, Finset.sum_add_distrib, mul_add]
        rw [add_sub_add_comm, add_div] }
  have score : τ * budget d ≤ (∑ p, bp p d) - M*A.score d :=
    (mul_div_cancel₀ _ hτ.ne').le
  let z (x : (Fin n → L) × Word n d) : ℤ := ∏ j, Rat.integerIndex (a (x.1 j) (x.2 j))
  let c := sector i a A cn n d ne
  have mass : log (Charges.mass c.z) ≤ n*C + budget d := by
    have pos := Charges.mass_pos c.z (congrFun c.cast) c.live
    have me : Charges.mass c.z = Charges.mass z := mass_expand _ (A.sectorView_separates n d) z
    rw [log_le_iff_le_exp (Nat.cast_pos.mpr pos),me]
    let v := InfinitePlace.mk (algebraMap ℚ ℂ)
    suffices ∑ᶠ x, v (z x : ℚ) ≤ Real.exp (n*C + budget d) by
      let words := Fintype.ofFinite ((Fin n → L) × Word n d)
      simpa only [Charges.mass,finsum_eq_sum_of_fintype,Nat.cast_sum,Nat.cast_natAbs,
        InfinitePlace.map_intCast,Int.norm_eq_abs,Int.cast_abs] using this
    refine Arch.finite_table (fun p : L × Deg X I => (a p.1 p.2 : ℚ))
      (fun p => budget p.2) C ?_ n (fun (x : (Fin n → L) × Word n d) j =>
        (x.1 j,x.2 j)) ?_ _ ?_ (fun x => (z x:ℚ)) ?_ v
    · intro w t
      simpa only [budget,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← neg_div,neg_sub] using hs w t
    · intro x y h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (Word.ext fun j => congrArg Prod.snd (congrFun h j))
    · intro x
      simp only [← map_sum,Word.sum_eq]
    · intro x
      simp only [z,Int.cast_prod,Rat.integerIndex_cast]

  exact (mul_le_mul_of_nonneg_left mass hτ.le).trans
    ((mul_add ..).trans_le ((add_le_add le_rfl score).trans_eq (add_sub_assoc ..).symm))

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
