module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Scalars.Value

/-!
# Coefficient ring for local tag certificates

At a finite place we can construct certificates over the valuation ring in
the number field itself. (In particular we can use the same thermal fields
as in product-formula variations; no completion morphisms needed.) Package
a few corollaries of the place API in these terms.
-/

@[expose] public noncomputable section

open NumberField IsLocalRing WithZero

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- Valuation ring at a finite place. -/
abbrev whole : ValuationSubring K := (v.reading).valuationSubring

lemma abv_whole_le_one (x : v.whole) : v.abv (x : K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr x.property

/-- Inclusion of global integers into the coefficient ring. -/
def toWhole : 𝓞 K →+* v.whole :=
  (algebraMap (𝓞 K) K).codRestrict _ fun x => v.reading_le_one x

@[simp] lemma coe_toWhole (x : 𝓞 K) : (v.toWhole x : K) = x := rfl

lemma residue_nat_zero (n : ℕ) :
    residue v.whole (n:v.whole) = 0 ↔ v.resPrime.val ∣ n := by
  rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  simpa using v.nat_lt_one n

end OAI.NumberTheory.Transcendence.Arith.FinPlace
