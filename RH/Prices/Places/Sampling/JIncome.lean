module
public import RH.Prices.Places.Sampling.JDebit
public import RH.Bounds.PrimePowers.Sector.SectorChildren
public import RH.Digits.Arithmetic.RatIntegerLine
public import RH.Bounds.PrimePowers.Schedule.SectorIncome
import all RH.Bounds.PrimePowers.Schedule.SectorIncome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The archimedean estimate only needs the sum on the original nonzero
word column. No geometric projection of its exact real support enters. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Real NumberField
open ExactPrice ExactPrice.Names
open Certified.RationalRead.LocalBound.FiniteDemand
open Certified.RationalRead
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe

open Window Activation Graded
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K)
  {L X I : Type} [Finite L] [Finite X] [Finite I]

private lemma mass_expand {Y : Type} [Finite Y] (V : View Plane Y) (sep : V.Separates)
    (z : Y → ℤ) : Charges.mass (V.expand z) = Charges.mass z := by
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite V.Space
  simp only [Charges.mass,finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective V.encode sep.injective _ _ ?_ ?_).symm
  · intro k hk
    simp [V.expand_of_notMem _ hk]
  · intro x
    rw [sep.expand_encode]

section
variable (i : ℚ →+* K) (a : L → Deg X I → 𝓞 ℚ)
    (A : Graded K L X I) (cn : A.coeff = fun l d => i (a l d)) (n : ℕ) (d : Deg X I)

omit [NumberField K] [PrimeBase K] [Finite X] [Finite L] [Finite I] in
include cn in
lemma whole (x : (Fin n → L) × Word n d) :
    A.sector n d x = ((∏ j, Rat.integerIndex (a (x.1 j) (x.2 j)) : ℤ) : K) := by
  rw [← map_intCast i]
  simp only [Graded.sector,cn,Int.cast_prod,Rat.integerIndex_cast,map_prod]

def sector (ne : A.sector n d ≠ 0) : Column K :=
  let V := A.sectorView n d
  let z (x : (Fin n → L) × Word n d) : ℤ := ∏ j, Rat.integerIndex (a (x.1 j) (x.2 j))
  { X := V.Space
    finite := inferInstance
    L := V.layout
    T := V.expand (A.sector n d)
    live := (not_congr ((A.sectorView_separates n d).expand_eq_zero _)).mpr ne
    z := V.expand z
    cast := by
      rw [show A.sector n d = (Int.castRingHom K) ∘ z from funext (whole i a A cn n d),
        V.expand_hom]
      rfl }

end

theorem burn (i : ℚ →+* K) (s : Finset Nat.Primes)
    (a : L → Deg X I → 𝓞 ℚ) (budget : Deg X I →+ ℝ) (C : ℝ)
    (hs : ∀ (v : InfinitePlace ℚ) (u : Finset (L × Deg X I)),
      ∑ p ∈ u, v (a p.1 p.2) * Real.exp (-budget p.2) ≤ Real.exp C)
    (M τ : ℝ) (hm : M = s.card) (hτ : 0 < τ)
    (neg : Graded K L X I) (cn : neg.coeff = fun l d => i (a l d))
    (n : ℕ) (hn : 0 < n) (d : Deg X I) (ne : neg.sector n d ≠ 0)
    {δ : ℝ} (ep : 0 < δ) (A : ℝ) (score : M * (A - neg.score d) = τ * budget d)
    : ∀ᶠ u in series Z, M * observation u.2 neg n d ≤
      (∑ p : ↥s, ((sector i a neg cn n d ne).term s τ p u + A)/n) + τ*C + δ := by
  let z (x : (Fin n → L) × Word n d) : ℤ := ∏ j, Rat.integerIndex (a (x.1 j) (x.2 j))
  have arch : ∑ᶠ x, |(z x : ℝ)| ≤ Real.exp (n*C + budget d) := by
    let v := InfinitePlace.mk (algebraMap ℚ ℂ)
    suffices ∑ᶠ x, v (z x : ℚ) ≤ Real.exp (n*C + budget d) by
      simpa only [InfinitePlace.map_intCast,Int.norm_eq_abs,Int.cast_abs] using this
    refine Arch.finite_table (fun p : L × Deg X I => (a p.1 p.2 : ℚ))
      (fun p => budget p.2) C hs n (fun (x : (Fin n → L) × Word n d) j =>
        (x.1 j,x.2 j)) ?_ _ ?_ (fun x => (z x:ℚ)) ?_ v
    · intro x y h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (Word.ext fun j => congrArg Prod.snd (congrFun h j))
    · intro x
      simp only [← map_sum,Word.sum_eq]
    · intro x
      simp only [z,Int.cast_prod,Rat.integerIndex_cast]

  have nz : z ≠ 0 := by
    intro e
    apply ne
    funext x
    have h : neg.sector n d x = (z x:K) := whole i a neg cn n d x
    rw [h,e,Pi.zero_apply,Int.cast_zero,Pi.zero_apply]
  have mass := column_mass z nz arch
  let c := sector i a neg cn n d ne
  filter_upwards [c.pay s τ Z hτ ep] with u raw
  have me : Charges.mass c.z = Charges.mass z := mass_expand _ (neg.sectorView_separates n d) z
  rw [me,←hm] at raw
  change M * u.2.H (ticket (neg.sectorView n d).layout ((neg.sectorView n d).expand (neg.sector n d))) ≤
    (∑ p : ↥s, c.term s τ p u) + τ * (log (Charges.mass z)/2) + δ at raw
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have rn : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,← hm]
  unfold observation
  rw [←mul_div_assoc,div_le_iff₀ npos,add_mul,add_mul,div_mul_cancel₀ _ npos.ne']
  linarith only [raw,score,mul_le_mul_of_nonneg_left mass hτ.le,
    mul_le_mul_of_nonneg_right rn ep.le]

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
