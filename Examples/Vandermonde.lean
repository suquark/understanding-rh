import RH.Digits.Recovery.BinomialRead
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Three integer samples and their binomial digits.

The integer identities hold for every signal, including negative integers.
The two matrices use the three indicated samples. The valuation formula
at the end applies to any distinct integers. -/

namespace VandermondeCheck
open Matrix Finset UniformDigits.BinomialRead

/-- Dividing by two is exact for every integer, including negative signals. -/
def B (z : ℤ) : ℤ := (z - z^2) / 2

theorem twice_B (z : ℤ) : 2 * B z = z - z^2 := by
  apply Int.mul_ediv_cancel_of_dvd
  rw [show z - z^2 = -((z-1)*((z-1)+1)) by ring]
  exact dvd_neg.mpr (Int.two_dvd_mul_add_one (z-1))

/-- Specialize the full binomial translation to zero perturbation. -/
theorem zero_layers (z : ℤ) (j : ℕ) :
    Polynomial.aeval ((z:ℚ)+0) (poly (2^j)) = (digit z j : ℚ) := by
  rw [digit,add_zero,eval_poly]
  exact (Ring.map_choose (Int.castRingHom ℚ) _ _).symm

theorem odd_formula (r : ℤ) : B (2*r+1) - r = -2*r*(r+1) := by
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [mul_sub,twice_B]
  ring

theorem odd_layers (r : ℤ) :
    B (2*r+1) ≡ r [ZMOD 4] ∧ B (B (2*r+1)) ≡ B r [ZMOD 2] := by
  obtain ⟨q,hq⟩ := Int.two_dvd_mul_add_one r
  have eq : B (2*r+1) = r - 4*q := by
    rw [← sub_add_cancel (B (2*r+1)) r,odd_formula,mul_assoc,hq]
    ring
  rw [eq,Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  refine ⟨⟨q,by ring⟩,⟨q*(1-2*r+4*q),?_⟩⟩
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [mul_sub,twice_B,twice_B]
  ring

/-- The value of a binomial polynomial, divided in the integers
    before reduction, gives the bit without an auxiliary correction. -/
theorem corrected_bit (z : ℤ) (j : ℕ) :
    digit z j ≡ z / 2^j [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff (digit z j) (z / 2^j) 2).mp
  rw [digit_mod]
  exact ZMod.intCast_mod _ 2

theorem odd_bits (r : ℤ) :
    r ≡ (2*r+1)/2 [ZMOD 2] ∧ B r ≡ (2*r+1)/4 [ZMOD 2] := by
  refine ⟨by rw [show (2*r+1)/2 = r by omega],?_⟩
  let y := r / 2
  have hy : (2*r+1)/4 = y := by unfold y; omega
  rw [hy, Int.modEq_iff_dvd]
  rcases (show r = 2*y ∨ r = 2*y+1 by unfold y; omega) with h|h
  · refine ⟨y^2,?_⟩
    have k := twice_B r
    rw [h] at k
    rw [h]
    linarith only [k]
  · refine ⟨y*(y+1),?_⟩
    have k := twice_B r
    rw [h] at k
    rw [h]
    linarith only [k]

theorem first_two (r : ℤ) :
    digit (2*r+1) 1 ≡ r [ZMOD 2] ∧ digit (2*r+1) 2 ≡ B r [ZMOD 2] := by
  exact ⟨(corrected_bit _ 1).trans (odd_bits r).1.symm,
    (corrected_bit _ 2).trans (odd_bits r).2.symm⟩

/-- The third iterate at 3 is odd, while the actual order-eight
    binomial coefficient vanishes. Test a negative input as well. -/
theorem correction_example :
    B^[3] (3:ℤ) = -21 ∧ ¬ B^[3] (3:ℤ) ≡ 3 / 8 [ZMOD 2] ∧
    digit 3 3 = 0 ∧ digit (-3) 2 ≡ 1 [ZMOD 2] := by
  refine ⟨by decide, by decide, ?_, (corrected_bit _ _).trans (by decide)⟩
  change Ring.choose ((3:ℕ):ℤ) 8 = 0
  rw [Ring.choose_natCast,Nat.choose_eq_zero_of_lt (by decide),Nat.cast_zero]

abbrev M (R : Type) := Matrix (Fin 3) (Fin 3) R

def sample : Fin 3 → ℤ := ![5,7,11]
def V : M ℤ := !![1,5,25; 1,7,49; 1,11,121]
def W : M ℤ := !![1,2,-1; 1,3,-3; 1,5,-10]
def A : M ℚ := !![1,-1/2,-3/8; 0,1/2,1/2; 0,0,-1/8]

theorem sample_rows :
    V = vandermonde sample ∧
    ∀ i, let r := (sample i - 1)/2
         sample i = 2*r+1 ∧ W i = ![1,r,B r] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> decide

theorem sample_bits (i : Fin 3) :
    W i 1 ≡ sample i / 2 [ZMOD 2] ∧ W i 2 ≡ sample i / 4 [ZMOD 2] := by
  have h := odd_bits ((sample i - 1) / 2)
  rw [← (sample_rows.2 i).1] at h
  rw [(sample_rows.2 i).2]
  exact h

theorem determinants : V.det = 48 ∧ W.det = -3 ∧ A.det = -1/16 := by
  norm_num [V,W,A,det_fin_three]

def L : M ℤ := !![1,0,0; -1,1,0; 2,-3,1]
def R : M ℤ := !![1,-5,35; 0,1,-12; 0,0,1]
def D : M ℤ := !![1,0,0; 0,2,0; 0,0,24]

theorem diagonal_form : IsUnit L ∧ IsUnit R ∧ L * V * R = D := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_isUnit_det]
  refine ⟨?_,?_,?_⟩
  · norm_num [L,det_fin_three]
  · norm_num [R,det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

theorem rational_columns : W.map (Int.castRingHom ℚ) = V.map (Int.castRingHom ℚ) * A := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_three, W, V, A]

/-- Reduce the integer entries after the division has been performed. -/
def red (p : ℕ) (X : M ℤ) : M (ZMod p) := X.map (Int.castRingHom _)

theorem mod_two :
    red 2 V = !![1,1,1; 1,1,1; 1,1,1] ∧
    red 2 W = !![1,0,1; 1,1,1; 1,1,0] ∧ IsUnit (red 2 W) := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_three]
    decide

theorem mod_three :
    red 3 V = !![1,2,1; 1,1,1; 1,2,1] ∧
    red 3 W = !![1,2,2; 1,0,0; 1,2,2] ∧
    (red 3 V).det = 0 ∧ (red 3 W).det = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [det_fin_three]
    decide
  · rw [det_fin_three]
    decide

/-- Integer binomial coefficients of degrees 0, 2 and 4. The same
    two binary columns result from W on the three odd inputs. -/
def Z : M ℤ := !![1,10,5; 1,21,35; 1,55,330]

theorem sample_layers :
    (∀ i, Z i = ![1,digit (sample i) 1,digit (sample i) 2]) ∧
    Z ≠ W ∧ red 2 Z = red 2 W := by
  have formula (n j : ℕ) : digit (n:ℤ) j = (n.choose (2^j):ℤ) :=
    Ring.choose_natCast _ _
  refine ⟨?_,fun h => ?_,?_⟩
  · intro i
    have e : sample i = ((sample i).toNat:ℤ) := by fin_cases i <;> decide
    rw [e,formula,formula]
    fin_cases i <;> decide
  · exact (by decide : Z 0 1 ≠ W 0 1) (congrArg (fun M => M 0 1) h)
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem rank_reduced (p : ℕ) :
    (red p V).rank = (red p D).rank := by
  let f : M ℤ →+* M (ZMod p) := (Int.castRingHom _).mapMatrix
  have h := congrArg f diagonal_form.2.2
  rw [map_mul,map_mul] at h
  have hL := (isUnit_iff_isUnit_det _).mp (diagonal_form.1.map f)
  have hR := (isUnit_iff_isUnit_det _).mp (diagonal_form.2.1.map f)
  change (f V).rank = (f D).rank
  rw [← h,rank_mul_eq_left_of_isUnit_det _ _ hR,rank_mul_eq_right_of_isUnit_det _ _ hL]

/-- The change of columns is invertible modulo three. -/
theorem columns_three :
    let A₃ : M (ZMod 3) := !![1,1,0; 0,2,2; 0,0,1]
    IsUnit A₃ ∧ red 3 W = red 3 V * A₃ := by
  intro A₃
  constructor
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_three]
    decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

theorem ranks : (red 2 V).rank = 1 ∧ (red 3 V).rank = 2 ∧
    (red 2 W).rank = 3 ∧ (red 3 W).rank = 2 := by
  have h2 : red 2 D = diagonal ![1,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h3 : red 3 D = diagonal ![1,2,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨unit,cols⟩ := columns_three
  rw [cols, rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp unit),
    rank_reduced,rank_reduced,h2,h3,rank_diagonal,rank_diagonal,
    rank_of_isUnit _ mod_two.2.2]
  decide

/-- Over the binary field even an arbitrary change of columns cannot
    recover W once V has already been reduced. -/
theorem no_binary_columns : ¬ ∃ C : M (ZMod 2), red 2 W = red 2 V * C := by
  rintro ⟨C,h⟩
  have lim := rank_mul_le_left (red 2 V) C
  rw [←h,ranks.2.2.1,ranks.1] at lim
  contradiction

section Collisions

variable {n : ℕ} {p : ℕ}

/-- An unordered pair occurs once at each positive depth at which
    its two residues coincide. -/
def collisions (x : Fin n → ℤ) (p k : ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Ioi i, if x i ≡ x j [ZMOD (p:ℤ)^k] then 1 else 0

theorem sample_counts :
    collisions sample 2 1 = 3 ∧ collisions sample 2 2 = 1 ∧ collisions sample 2 3 = 0 ∧
    collisions sample 3 1 = 1 ∧ collisions sample 3 2 = 0 := by decide

variable [Fact p.Prime]

private theorem prod_val {α : Type} (s : Finset α) (f : α → ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, padicValInt.mul (hf i (mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr hs),ih hs]

private theorem pair_count (a b : ℤ) (hab : a ≠ b) (d : ℕ)
    (top : ¬ a ≡ b [ZMOD (p:ℤ)^(d+1)]) :
    padicValInt p (b-a) =
      ∑ k ∈ Icc 1 d, if a ≡ b [ZMOD (p:ℤ)^k] then 1 else 0 := by
  have criterion (k : ℕ) : a ≡ b [ZMOD (p:ℤ)^k] ↔ k ≤ padicValInt p (b-a) := by
    rw [Int.modEq_iff_dvd,padicValInt_dvd_iff,or_iff_right (sub_ne_zero.mpr hab.symm)]
  have last : padicValInt p (b-a) ≤ d := Nat.lt_succ_iff.mp
    (lt_of_not_ge fun q => top ((criterion _).mpr q))
  have eq : {k ∈ Icc 1 d | a ≡ b [ZMOD (p:ℤ)^k]} = Icc 1 (padicValInt p (b-a)) := by
    ext k
    simp only [mem_filter, mem_Icc, criterion]
    omega
  rw [sum_boole,eq,Nat.card_Icc]
  simp

/-- Once every pair has separated, summing the preceding counts gives
    the exact valuation, for any number of samples in any order. -/
theorem det_valuation (x : Fin n → ℤ) (d : ℕ)
    (sep : ∀ i j, i < j → ¬ x i ≡ x j [ZMOD (p:ℤ)^(d+1)]) :
    padicValInt p (vandermonde x).det = ∑ k ∈ Icc 1 d, collisions x p k := by
  have ne (i j : Fin n) (h : j ∈ Ioi i) : x i ≠ x j :=
    fun e => sep i j (mem_Ioi.mp h) (e ▸ Int.ModEq.refl _)
  have nonzero (i : Fin n) : ∀ j ∈ Ioi i, x j - x i ≠ 0 :=
    fun j h => sub_ne_zero.mpr (ne i j h).symm
  rw [det_vandermonde,prod_val _ _ (fun i _ => Finset.prod_ne_zero_iff.mpr (nonzero i))]
  unfold collisions
  rw [sum_comm (s := Icc 1 d)]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_val _ _ (nonzero i),sum_comm (s := Icc 1 d)]
  exact sum_congr rfl fun j h => pair_count _ _ (ne i j h) d (sep i j (mem_Ioi.mp h))

/-- Every list of distinct samples has a separating depth. Beyond it
    all counts vanish and every further partial sum has the same value. -/
theorem distinct_samples (x : Fin n → ℤ) (hx : Function.Injective x) :
    ∃ d : ℕ, (∀ k > d, collisions x p k = 0) ∧
      ∀ m ≥ d, padicValInt p (vandermonde x).det = ∑ k ∈ Icc 1 m, collisions x p k := by
  let v := fun i j => padicValInt p (x j - x i)
  let d := univ.sup fun i => univ.sup (v i)
  have sep (k : ℕ) (hk : d < k) (i j : Fin n) (h : i < j) :
      ¬ x i ≡ x j [ZMOD (p:ℤ)^k] := by
    rw [Int.modEq_iff_dvd,padicValInt_dvd_iff,or_iff_right (sub_ne_zero.mpr (hx.ne h.ne'))]
    have h₁ : v i j ≤ univ.sup (v i) := le_sup (f:=v i) (mem_univ j)
    have h₂ : univ.sup (v i) ≤ d := le_sup (f:=fun a => univ.sup (v a)) (mem_univ i)
    exact not_le.mpr ((h₁.trans h₂).trans_lt hk)
  refine ⟨d,?_,fun m hm => det_valuation x m (sep _ (Nat.lt_succ_of_le hm))⟩
  intro k hk
  exact sum_eq_zero fun i _ => sum_eq_zero fun j hj => ite_eq_right (sep k hk i j (mem_Ioi.mp hj))

theorem sample_values : padicValInt 2 V.det = 4 ∧ padicValInt 3 V.det = 1 := by
  rw [sample_rows.1, det_valuation (p:=2) sample 2 (by decide),
    det_valuation (p:=3) sample 1 (by decide)]
  decide

private theorem valuation_at (z : ℤ) (d : ℕ)
    (yes : (p:ℤ)^d ∣ z) (no : ¬ (p:ℤ)^(d+1) ∣ z) :
    padicValInt p z = d := by
  rw [padicValInt_dvd_iff] at yes no
  omega

theorem diagonal_exponents :
    (fun i => padicValInt 2 (D i i)) = ![0,1,3] ∧
    (fun i => padicValInt 3 (D i i)) = ![0,0,1] := by
  constructor <;> funext i <;> fin_cases i <;> apply valuation_at <;> decide

end Collisions

#print axioms twice_B
#print axioms zero_layers
#print axioms odd_formula
#print axioms odd_layers
#print axioms first_two
#print axioms corrected_bit
#print axioms odd_bits
#print axioms correction_example
#print axioms sample_rows
#print axioms sample_bits
#print axioms determinants
#print axioms diagonal_form
#print axioms rational_columns
#print axioms mod_two
#print axioms mod_three
#print axioms sample_layers
#print axioms columns_three
#print axioms ranks
#print axioms no_binary_columns
#print axioms sample_counts
#print axioms det_valuation
#print axioms distinct_samples
#print axioms sample_values
#print axioms diagonal_exponents

end VandermondeCheck
