module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Sampling.JDebit
public import RH.Bounds.PrimePowers.Sector.SectorChildren
public import RH.Digits.Arithmetic.RatIntegerLine
public import RH.Bounds.PrimePowers.Schedule.SectorIncome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bound all prime scores on the same nonzero sector. The absolute sum
before expanding the view suffices because the view separates its words. -/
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

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
