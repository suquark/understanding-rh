import Supplement.Sector.TicketInput
import Supplement.Sector.TicketCoordinates
import RH.Digits.Recovery.BinomialMask

/-! The integer coefficient in one copy of the masked table.
Each tap is a constant minus one distinct row variable. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Thermal.Witness
open UniformDigits.BinomialRead NumberField

namespace TicketInput

/-- Coefficient of Y^d in (choose(z,2^j) - Y)^p.
The choose factor vanishes when the degree exceeds the power. -/
def entry (z : ℤ) (j p d : ℕ) : ℤ :=
  (-1:ℤ)^d * p.choose d * (Ring.choose z (2^j))^(p-d)

variable {L S S' : Type} [Fintype S]

def coeff (z : S → L → ℤ) (j : S → ℕ) : Coeff L S :=
  fun l p d => ∏ i, entry (z i l) (j i) (p i) (d i)

theorem coeff_relabel [Fintype S'] (z : S → L → ℤ) (j : S → ℕ)
    (z' : S' → L → ℤ) (j' : S' → ℕ) (φ : S ≃ S')
    (hz : ∀ i, z i = z' (φ i)) (hj : ∀ i, j i = j' (φ i))
    (l : L) (p d : S' → ℕ) :
    coeff z j l (p ∘ φ) (d ∘ φ) = coeff z' j' l p d :=
  Fintype.prod_equiv φ _ _ fun i => by simp only [Function.comp_apply,hz,hj]

namespace Bin

open MvPolynomial (C X monomial)
variable {R Y : Type} [CommRing R]

private theorem head_pow (y : Y) (z : ℤ) (j p : ℕ) :
    (C (digit z j : R) - X y)^p =
      ∑ d ∈ Finset.range (p+1), monomial (Finsupp.single y d) (entry z j p d : R) := by
  rw [sub_eq_add_neg, ← neg_one_mul (X y : MvPolynomial Y R),
      ← map_one (C : R →+* MvPolynomial Y R), ← map_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_pow, ← map_pow C, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      ← map_pow C, mul_comm _ (C _), MvPolynomial.C_mul_monomial,
      ← map_natCast C, mul_comm _ (C _), MvPolynomial.C_mul_monomial]
  simp only [entry,digit,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg,Int.cast_one]
  congr 1
  ring

/-- Only one tuple of degrees can contribute. Its coordinates are
the requested exponents pulled back along the row equivalence. -/
theorem separated (e : S ≃ Y) (z : S → ℤ) (j p : S → ℕ) (d : Y →₀ ℕ) :
    (∏ i, (C (digit (z i) (j i) : R) - X (e i))^(p i)).coeff d =
      ∏ i, (entry (z i) (j i) (p i) (d (e i)) : R) := by
  classical
  have axis (f : S → ℕ) (i : S) :
      (∑ a, Finsupp.single (e a) (f a)) (e i) = f i := by
    simp [Finset.sum_apply',Finsupp.single_apply]
  simp_rw [head_pow]
  unfold MvPolynomial.coeff
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  simp only [← MvPolynomial.monomial_sum_prod,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (fun i => d (e i))]
  · have eq : ∑ i, Finsupp.single (e i) (d (e i)) = d := by
      ext y
      obtain ⟨i,rfl⟩ := e.surjective y
      exact axis _ _
    exact ite_eq_left eq
  · intro f _ ne
    refine ite_eq_right fun eq => ne ?_
    funext i
    exact (axis f i).symm.trans (DFunLike.congr_fun eq (e i))
  · intro missing
    split
    · by_contra ne
      apply missing
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le
        (le_of_not_gt fun h => ne (Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [entry,Nat.choose_eq_zero_of_lt h]))))
    · rfl


variable {ι : Type} [Fintype ι] (A : ι → Intervals) (n w H : ℕ)
local notation "M" => Rows.mask A n w H

theorem tap_eq (V : View Plane L) (z : Rows.Index A n w → L → ℤ)
    (j : Rows.Index A n w → ℕ) (i : Rows.Index A n w) (l : L) :
    (V.maskBose M (letters R z j)).tap (tapEquiv A n w H i) l =
      C (digit (z i l) (j i) : R) - X (rowEquiv A n w H i) := by
  let _ : Unique (M i).Y := rowUnique A n w H i
  change (Signal.rename (Y:=Row A n w H) Sum.inl (Signal.C (X:=Empty) (letters R z j i)) -
    ∑ y : (M i).Y, Signal.var (L:=L) (R:=R) (X:=Row A n w H) (Sum.inr ⟨i,y⟩)) l = _
  rw [Signal.rename_C,Fintype.sum_unique,Pi.sub_apply,Signal.C_apply,Signal.var_apply]
  rfl

end Bin

open Bin

/-- Coefficient equality for the ordinary rational sector, including its sign. -/
theorem coeff_ok {ι : Type} [Fintype ι] {K : Subfield ℂ}
    (ρ : 𝓞 ℚ →+* K) (V : View Plane L) (A : ι → Intervals) (n w H : ℕ)
    (z : Rows.Index A n w → L → ℤ) (j : Rows.Index A n w → ℕ) (t : ℝ)
    (l : L) (D : Graded.Deg (Row A n w H) (Tap A n w H)) :
    (coeff z j l (D.2 ∘ tapEquiv A n w H) (D.1 ∘ rowEquiv A n w H) : K) =
      (data ρ V (Rows.mask A n w H) (letters (𝓞 ℚ) z j) t).coeff l D := by
  classical
  let T := (V.maskBose (Rows.mask A n w H) (letters (𝓞 ℚ) z j)).map ρ
  have head (i : Rows.Index A n w) : T.tap (tapEquiv A n w H i) l =
      MvPolynomial.C (digit (z i l) (j i) : K) - MvPolynomial.X (rowEquiv A n w H i) := by
    change MvPolynomial.map ρ ((V.maskBose (Rows.mask A n w H)
      (letters (𝓞 ℚ) z j)).tap (tapEquiv A n w H i) l) = _
    rw [tap_eq,map_sub,MvPolynomial.map_C,MvPolynomial.map_X,map_intCast]
  let _ := Fintype.ofFinite (Tap A n w H)
  change _ = (D.2.prod (fun i r => T.tap i ^ r) l).coeff D.1
  rw [Finsupp.prod_fintype _ _ (by simp),Finset.prod_apply]
  change _ = (∏ i : Tap A n w H, T.tap i l ^ D.2 i).coeff D.1
  rw [← Equiv.prod_comp (tapEquiv A n w H) (fun i => T.tap i l ^ D.2 i)]
  simp only [head,coeff,Function.comp_apply,Int.cast_prod]
  exact (separated (rowEquiv A n w H) (fun i => z i l) j (D.2 ∘ tapEquiv A n w H) D.1).symm

end TicketInput
