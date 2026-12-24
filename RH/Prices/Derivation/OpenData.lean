module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Local

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Arith Tensor Schanuel TensorHeight NumberField
open scoped Classical
namespace Certified.FiniteInput
variable {K : Type} [Field K] [NumberField K] [Rows K]

/-- The finite prime rows and one ordinary absolute value. -/
abbrev Places (K : Type) [Field K] [Rows K] := LocalIndex K

def read {A : Type} (a : Places K → A) : LocalIndex K → A := a

def ledger (a : Places K → ℤ) : ℤ :=
  (∑ v : Row K, (v.val.deg:ℤ)*(a (.inl v)+1)) +
    (a (.inr ()) + 1)

lemma tax_iff (a : Places K → ℤ) :
    tax (fun t => (↑(read a t):ℝ)) ≤ -1 ↔ ledger a ≤ 0 := by
  let f := fun t => (↑(read a t):ℝ)
  have add : tax (fun t => f t + 1) = tax f + 1 := by
    rw [tax_add,tax_const]
  have eq : (ledger a : ℝ) = mass (fun t => f t + 1) := by
    unfold ledger mass
    push_cast
    have degree (v : FinPlace K) : v.deg = 1 := rfl
    simp only [f, read, PrimeBase.fin_weight, degree, Nat.cast_one, one_mul]
  change tax f ≤ _ ↔ _
  rw [← zero_sub (1:ℝ),le_sub_iff_add_le,← add,tax,div_le_iff₀ total_pos,zero_mul,← eq]
  norm_cast

end Certified.FiniteInput
