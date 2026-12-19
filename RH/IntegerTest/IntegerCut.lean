import RH.IntegerTest.Threshold

/-! Exact natural number comparison at a station. D is a perfect square.
The product U uses integer exponents because each p² divides D. -/
namespace ResidueGrowth.Grid
open Real ExactPrice Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def integerCut (q b m : ℕ) (S : Finset Nat.Primes) : Bool :=
  let D := Tally.radical S ^ 2
  let U := Tally.amount S D
  let e := (2*b+1)*D
  decide (U * (2*m)^e ≤ q^D * (2*m+1)^e)

private theorem compare (U D q b m : ℕ) (hu : 0 < U) (hd : 0 < D)
    (hq : 0 < q) (hm : 0 < m) :
    U * (2*m)^((2*b+1)*D) ≤ q^D * (2*m+1)^((2*b+1)*D) ↔
      log U / D ≤ log q + ((2:ℝ)*b+1) * log (1+1/(2*(m:ℝ))) := by
  have hp : (0:ℝ) < 2*m := by positivity
  have add : 1+1/(2*(m:ℝ)) = (2*m+1)/(2*(m:ℝ)) := by field_simp
  rw [add,log_div (by positivity) hp.ne',← Nat.cast_le (α:=ℝ),
    ← log_le_log_iff (by positivity) (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  simp only [log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [div_le_iff₀ (by positivity : (0:ℝ)<D)]
  constructor <;> intro h <;> linarith only [h]

theorem integerCut_iff (S : Finset Nat.Primes) {q b m : ℕ}
    (hq : 0 < q) (hb : 0 < b) (hm : 0 < m) :
    integerCut q b m S = true ↔ (price S).le (cap q b m (2*b-1)) = true := by
  rw [integerCut,decide_eq_true_eq,Amount.le_iff,value_at_cut hb]
  simp only [price,Amount.val,Rat.cast_natCast]
  exact compare _ _ _ _ _ (Tally.amount_pos S _) (pow_pos (Tally.rad_pos S) 2) hq hm

def naturalTest (j A : ℕ) : Bool :=
  let b := base j A
  let m := b^j
  decide (∀ i ∈ inputs A b m (start j A),
    let s := result A q i
    s ∈ stationsFor A q b m i.1 ∧
    integerCut q b m (primesAt b m (ExactBands.rows q m i.2).2 s) = true)

theorem exact_test (j A : ℕ) :
    naturalTest j A = true ↔ cutoff j A (2 * base j A - 1) = true := by
  have hb : 0 < base j A := lt_of_lt_of_le (by decide : 0 < 2) (scale_ready j A).1
  have hm := pow_pos hb j
  rw [naturalTest,cutoff,decide_eq_true_eq,decide_eq_true_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  exact and_congr_right fun _ => integerCut_iff _ (by decide : 0 < q) hb hm

/-- A family of finite tests indexed by two natural numbers. -/
def AllNatural : Prop :=
  ∀ j, 100000 ≤ j → ∀ A, 0 < A → naturalTest j A = true

end ResidueGrowth.Grid
