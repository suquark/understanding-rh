module
public import Supplement.Matrix.MatrixRank
public import Supplement.Matrix.MatrixBatch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
/-! The sample at 5, 7, 11 and a diagonal with the same determinant
and the same rank at every prime can be separated on actual rows. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Example
abbrev M := Matrix (Fin 3) (Fin 3) ℤ
def v : Fin 3 → ℕ := ![1,2,24]
def u : Fin 3 → ℕ := ![1,4,12]
def V : M := !![1,5,25; 1,7,49; 1,11,121]
def U : M := form u
def L : M := !![1,0,0; -1,1,0; 2,-3,1]
def R : M := !![1,-5,35; 0,1,-12; 0,0,1]
def Linv : M := !![1,0,0; 1,1,0; 1,3,1]
def Rinv : M := !![1,5,25; 0,1,12; 0,0,1]

theorem forward : L*V*R = form v := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem back : Linv * form v * Rinv = V := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem det : V.det = 48 ∧ U.det = 48 := by
  norm_num [V,U,Matrix.det_fin_three,form,u,Fin.prod_univ_three]

theorem vpos : ∀ i, v i ≠ 0 := by decide
theorem upos : ∀ i, u i ≠ 0 := by decide

theorem all_primes (p : ℕ) [hp : Fact p.Prime] :
    (reduce p V).rank = (reduce p U).rank := by
  rw [rank_of_form V v vpos L R Linv Rinv forward back,
    rank_of_form U u upos 1 1 1 1 (by simp [U]) (by simp [U])]
  have t : p ∣ 4 ↔ p ∣ 2 := by
    rw [show 4 = 2*2 from rfl,hp.out.dvd_mul,or_self]
  have l : p ∣ 24 ↔ p ∣ 12 := by
    rw [show 24 = 2*12 from rfl,hp.out.dvd_mul]
    exact or_iff_right_of_imp fun h => dvd_trans h (by decide)
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,padicValNat.eq_zero_iff,
    vpos,upos,false_or]
  fin_cases i <;> simp [u,v,t,l]

private theorem valuation (a d : ℕ) (lo : 2^d ∣ a) (hi : ¬2^(d+1) ∣ a) :
    padicValNat 2 a = d := by
  rw [padicValNat_dvd_iff] at lo hi
  omega

theorem levels :
    (fun i => padicValNat 2 (v i)) = ![0,1,3] ∧
    (fun i => padicValNat 2 (u i)) = ![0,2,2] := by
  constructor <;> funext i <;> fin_cases i <;> apply valuation <;> decide

theorem values :
    phi 2 v 1 1 = log (13/8) ∧ phi 2 u 1 1 = log (3/2) := by
  have e (n : ℕ) : exp (-(1 * log (2:ℕ) * n) / 1) = ((2:ℝ)^n)⁻¹ := by
    rw [one_mul,div_one,exp_neg,mul_comm,exp_nat_mul,exp_log (by norm_num : 0 < ((2:ℕ):ℝ))]
    norm_num
  unfold phi formula
  rw [levels.1,levels.2]
  simp only [Fin.sum_univ_three,e]
  norm_num

theorem separated {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K)
    (d : Unified.Task K) (p : ↥d.primes) (h2 : p.val.resPrime.val = 2)
    (x y : Grid) (hd : dist (Survey.site x) (Survey.site y) = 1) (hr : d.rate = 1) :
    ∀ᶠ row in demand Z, price d p x y U row < price d p x y V row := by
  have lt : log (3/2) < log (13/8) := log_lt_log (by norm_num) (by norm_num)
  let ε := (log (13/8) - log (3/2))/3
  have he : 0 < ε := div_pos (sub_pos.mpr lt) (by norm_num)
  have pos : 0 < dist (Survey.site x) (Survey.site y) := hd.symm ▸ zero_lt_one
  filter_upwards [matrix_price Z d p x y V v vpos L R Linv Rinv forward back pos he,
    matrix_price Z d p x y U u upos 1 1 1 1 (by simp [U]) (by simp [U]) pos he] with row a b
  rw [h2,hr,Rat.cast_one,hd,values.1,abs_lt] at a
  rw [h2,hr,Rat.cast_one,hd,values.2,abs_lt] at b
  unfold ε at a b
  linarith only [a.1,b.2,lt]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Example
end
