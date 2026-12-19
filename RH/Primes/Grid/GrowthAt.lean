import RH.IntegerTest.Assembly.GrowthTest
import RH.Certificates.Logarithms.AlgebraicLog
import RH.Primes.Grid.ExactBands
import Mathlib.Data.Rat.Floor

/-! Compute a growth value exactly. The denominator is the square
of the product of the selected primes. Thus none of the local exponents
used by Tally.amount is rounded. -/
namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Tally Restart ExactPrice Finset

def price (S : Finset Nat.Primes) : Amount :=
  ⟨amount S (radical S ^ 2),radical S ^ 2,
    by exact_mod_cast amount_pos S _,pow_pos (rad_pos _) _⟩

theorem price_ok {S P : Finset Nat.Primes} (sub : S ⊆ P) :
    Real.log (amount S (radical P ^ 2)) / ((radical P ^ 2 : ℕ):ℝ) = ∑ p ∈ S, dLog p := by
  let d := radical P ^ 2
  have hd : 0 < d := pow_pos (rad_pos _) _
  have hp (p : Nat.Primes) (_ : p ∈ S) : (p.val:ℝ) ≠ 0 := by
    exact_mod_cast p.property.ne_zero
  rw [div_eq_iff (by positivity : (d:ℝ) ≠ 0),mul_comm,Finset.mul_sum]
  simp only [amount,Nat.cast_prod,Nat.cast_pow]
  rw [Real.log_prod (fun p h => pow_ne_zero _ (hp p h))]
  refine Finset.sum_congr rfl fun p h => ?_
  have hv : p.val ∣ radical P := dvd_prod_of_mem (fun j : Nat.Primes => j.val) (sub h)
  have hv' : p.val^2 ∣ d * (p.val-1) := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hv _) _
  rw [Real.log_pow,count,Nat.cast_div hv' (by rw [Nat.cast_pow]; exact pow_ne_zero _ (hp p h)),
    Nat.cast_mul,Nat.cast_sub p.property.pos,Nat.cast_one,dLog]
  simp only [Nat.cast_pow]
  ring

def primesAt (b m : ℕ) (D : Table) (x : ℚ) : Finset Nat.Primes :=
  let s := x / ((m:ℚ)^2 * (b:ℚ)^100)
  Band.scan (D.image fun w => (⌈w.1/s⌉₊,⌊w.2/s⌋₊))

theorem primesAt_ok (b m : ℕ) {D : Table} {I : Band} (h : Prints D I) (x : ℚ) :
    primesAt b m D x = I.primes ((x:ℝ)/Xval b m) := by
  let s := x / ((m:ℚ)^2 * (b:ℚ)^100)
  have v : (x:ℝ)/Xval b m = (s:ℝ) := by simp [s,Xval]
  rw [v,Band.primes,Band.ranges,h,Finset.image_image]
  refine congrArg Band.scan (Finset.image_congr ?_)
  intro w _
  change (⌈w.1/s⌉₊,⌊w.2/s⌋₊) = (⌈(w.1:ℝ)/s⌉₊,⌊(w.2:ℝ)/s⌋₊)
  simp only [← Rat.cast_div,← Int.ceil_toNat,← Int.floor_toNat,Rat.ceil_cast,Rat.floor_cast]

def quote (b m : ℕ) (D : Table) (x : ℚ) := price (primesAt b m D x)

theorem quote_ok (b m : ℕ) {D : Table} {I : Band} (h : Prints D I) (x : ℚ) :
    (quote b m D x).val = growth I (Xval b m) x := by
  rw [quote,price,Amount.val,Rat.cast_natCast,price_ok (Finset.Subset.refl _),primesAt_ok b m h]
  rfl

end ResidueGrowth.Grid
