module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Widths, balanced generators and representatives: shared data

See “Widths and representatives” and “What one digit must do” in the manuscript.
`DigitPrime K` records the reductions and the quantitative division rules.
The residue maps take values in `ZMod`, convenient e.g. when cyclic additive structure
is used. Archimedean estimates use a width predicate: the second argument is a
**log width** (positive in final uses as a height allowance, not required positive
by the definition; impose nonnegativity separately when needed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

/-- For elements of rings of integers (or `ℤ`), a bound at every embedding.
The ring-generic form makes it easy to use, e.g., on `ℤ` and `𝓞 K` together;
of course for some rings (e.g., a finite field) it would hold vacuously. -/
def WidthLE {R : Type*} [Semiring R] (x : R) (h : ℝ) : Prop :=
  ∀ σ : R →+* ℂ, ‖σ x‖ ≤ Real.exp h

/-- Main-term log width per digit. -/
def digitCost (K : Type) [Field K] [NumberField K] (q : ℕ) : ℝ :=
  Real.log q / Module.finrank ℚ K

/-- The first reduction determines the ideal used for every layer.
A divisor at depth j must divide all elements killed at that precision.
Beyond the fixed threshold h the divisor must itself vanish in layer one. -/
structure DigitPrime (K : Type) [Field K] [NumberField K] where
  q : ℕ
  prime_q : Nat.Prime q
  β : ℕ → 𝓞 K
  β_zero : β 0 = 1
  h : ℕ
  h_pos : 0 < h
  red (j : ℕ) : 𝓞 K →+* ZMod (q ^ j)
  cover_β (j) : RingHom.ker (red 1) ^ j ≤ Ideal.span {β j}
  large_β (j) : h ≤ j → β j ∈ RingHom.ker (red 1)
  ker_red (j) : RingHom.ker (red j) = RingHom.ker (red 1) ^ j
  rep (j : ℕ) : ZMod (q ^ j) → 𝓞 K
  red_rep (j) (x) : red j (rep j x) = x
  C : ℝ
  C_pos : 0 < C
  width_rep' (j) (x) : WidthLE (rep j x) (j * digitCost K q + C)
  width_step' (j : ℕ) : WidthLE (rep (j+1) (q^j : ℕ)) (j * digitCost K q + C)
  width_α' : WidthLE (q : 𝓞 K) (digitCost K q + C)
  width_β' (j) : WidthLE (β j) (j * digitCost K q + C)
  β_lower' (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp ((j : ℝ) * digitCost K q - C) ≤ ‖σ (β j)‖

namespace DigitPrime

attribute [simp] β_zero red_rep

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

instance : Fact (Nat.Prime P.q) := ⟨P.prime_q⟩

/-- Main-term log width per digit. -/
abbrev c : ℝ := digitCost K P.q

/-- Evaluation point for the low coefficients. -/
abbrev α : 𝓞 K := P.q

/-- A short representative of exactly the j-th digit. -/
def step (j : ℕ) : 𝓞 K := P.rep (j+1) (P.q^j : ℕ)

/-- The residue map to the prime field. -/
def res : 𝓞 K →+* ZMod P.q :=
  (ZMod.ringEquivCongr (pow_one P.q)).toRingHom.comp (P.red 1)

/-- Representatives modulo `α`. -/
def repOne : ZMod P.q → 𝓞 K :=
  fun x => P.rep 1 ((ZMod.ringEquivCongr (pow_one P.q)).symm x)

end DigitPrime

end OAI.NumberTheory.ExtendedRiemannHypothesis
