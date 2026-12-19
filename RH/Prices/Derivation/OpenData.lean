module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Local

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Arith Tensor Schanuel TensorHeight NumberField
open scoped Classical
namespace Certified.FiniteInput
variable {K : Type} [Field K] [NumberField K] [Rows K]
variable {X : Type} [Fintype X]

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

def Open (t : LocalIndex K) (v : X → K) (z : ℤ) : Prop :=
  match t with
  | .inl w => ∀ i, w.val.abv (v i) < (((2:ℚ)^z:ℚ) : ℝ)
  | .inr _ => ∑ i, ‖Rows.arch K (v i)‖ ^ 2 < ((((2:ℚ)^z:ℚ)^2:ℚ) : ℝ)

lemma Open.closed {t : LocalIndex K} {v : X → K} {z : ℤ} (h : Open t v z) :
    LocalBound t v z := by
  cases t with
  | inl w =>
    intro i
    specialize h i
    unfold RowBound
    rw [Real.rpow_intCast]
    push_cast at h
    exact h.le
  | inr =>
    unfold Open at h
    unfold LocalBound
    rw [Real.rpow_intCast]
    push_cast at h
    exact h.le

/-- At every infinite place the error table is the full tensor. -/
def errors (z : X → K) (e : Row K → X → K) : LocalIndex K → X → K :=
  Sum.elim e (fun _ => z)

def Clears (u : Places K → ℤ) (M N : ℕ) (z : X → K) (e : Row K → X → K) : Prop :=
  ∀ t, Open t (errors z e t) (read u t - 1 - M) ∧
    Open t (z-errors z e t) (read u t - 1 + N)

lemma Clears.closed {u : Places K → ℤ} {M N : ℕ} {z : X → K} {e : Row K → X → K}
    (h : Clears u M N z e) (t : LocalIndex K) :
    LocalBound t (errors z e t) ((↑(read u t):ℝ) - 1 - M) ∧
    LocalBound t (z-errors z e t) ((↑(read u t):ℝ) - 1 + N) := by
  simpa only [Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_natCast] using
    And.intro (h t).1.closed (h t).2.closed

end Certified.FiniteInput
