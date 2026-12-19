module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.UniformBounds

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Reserve
open NumberField
open Tensor TensorPrice
open scoped Classical

variable {K S : Type} [Field K] [NumberField K] [Rows K]

def rational (K : Type) [Field K] [NumberField K] [Rows K] : ℚ ≃+* K :=
  let : Arith.PrimeBase K := Rows.rational
  RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective,Arith.PrimeBase.onto⟩

def denom (r : Raw K S) := FiniteHeight.factor (rational K) (Set.finite_range r.val).toFinset

def cleared (r : Raw K S) (i : r.X) : ℤ :=
  FiniteHeight.entry (rational K) (Set.finite_range r.val).toFinset (r.val i)

lemma cleared_eq (r : Raw K S) (i : r.X) :
    (cleared r i:K) = denom r*r.val i := by
  apply (FiniteHeight.clears (rational K) (Set.finite_range r.val).toFinset).2
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_range_self i

/-- The square-sum includes repeated entries. The denominator is
the one computed on distinct entries by the short dual test. -/
def raw_cost (r : Raw K S) :=
  let := Fintype.ofFinite r.X
  Nat.clog 4 (∑ i, (cleared r i).natAbs ^ 2)

def cost : Obj K S → ℕ := by
  refine Quotient.lift raw_cost ?_
  intro a b h
  let := Fintype.ofFinite a.X
  let := Fintype.ofFinite b.X
  unfold raw_cost
  rcases (show Raw.Rel a b from h) with ⟨e,_,c⟩|⟨u,v⟩
  · have eq : (Set.finite_range a.val).toFinset = (Set.finite_range b.val).toFinset := by
      ext x
      simp only [Set.Finite.mem_toFinset]
      rw [show a.val = b.val ∘ e from funext c, e.surjective.range_comp]
    simp only [cleared,c,eq,← e.sum_comp]
  simp [cleared,u,v,FiniteHeight.entry,FiniteHeight.integer]

lemma multiple (r : Raw K S) : IntegralEntries (denom r • r.val) := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul,← cleared_eq]
  exact isIntegral_intCast _

/-- The finite places have unit weight. The ordinary absolute value is counted once. -/
def count (K : Type) [Field K] [Rows K] := Fintype.card (Row K) + 1

lemma total_eq (K : Type) [Field K] [NumberField K] [Rows K] :
    total K = (count K : ℝ) := by
  let : Arith.PrimeBase K := Rows.rational
  simp [total, Arith.PrimeBase.fin_weight, count]

lemma arch (r : Raw K S) :
    let := Fintype.ofFinite r.X
    LocalBound (.inr ()) (denom r • r.val) (cost r.obj) := by
  let := Fintype.ofFinite r.X
  change ∑ i, ‖Rows.arch K (denom r*r.val i)‖^2 ≤ ((2:ℝ)^(cost r.obj:ℝ))^2
  rw [Real.rpow_natCast,← pow_mul,mul_comm, pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  have h : ∑ i, (cleared r i).natAbs ^ 2 ≤ 4^(cost r.obj) :=
    Nat.le_pow_clog (by decide : 1 < 4) (∑ i, (cleared r i).natAbs ^ 2)
  simp only [← cleared_eq,map_intCast,Complex.norm_intCast]
  simpa only [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] using
    (Nat.cast_le (α:=ℝ)).mpr h

def cap (d : Menu K S) : ℕ := Finset.univ.sup fun x : ↥d => cost x.val

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Reserve
