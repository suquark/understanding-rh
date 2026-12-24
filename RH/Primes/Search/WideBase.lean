import RH.Primes.Tests.BinaryEndBase

/-! In each doubling interval cut M equal cells. At the first permitted
height a full cell already has integral width. All endpoints scale by
the same power of two when the search increments H. -/
open Finset Disk.Binary Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace RampWindow.Wide

def M (J t : ℕ) : ℕ := 32 * C J t * U J t
def offset (J t : ℕ) : ℕ := t*(6*J+307)+6
def unit (J t H : ℕ) : ℕ := 2^(H-offset J t)
def depth (J t : ℕ) : ℕ := t*(2*J+102)+(m J t+extra+8)
def left (J t H : ℕ) : ℕ := unit J t H * M J t
def right (J t H : ℕ) : ℕ := left J t H * 2^depth J t

theorem M_pos (J t : ℕ) : 0 < M J t :=
  Nat.mul_pos (Nat.mul_pos (by decide) (C_pos ..)) (U_pos ..)

theorem M_large (J t : ℕ) : 2*m J t ≤ M J t := by
  have mu : m J t ≤ U J t :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos (b_pos t) 100)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (b_pos t) 2)))
  exact Nat.mul_le_mul (by have := C_pos J t; omega) mu

theorem unit_pos (J t H : ℕ) : 0 < unit J t H := Nat.pow_pos (by decide)

theorem fits {J t H : ℕ} (hj : 100000 ≤ J) (ht : 0 < t) (hh : 20*J*t ≤ H) :
    offset J t ≤ H := by
  have p := Nat.mul_le_mul_left t hj
  unfold offset
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm t 6,mul_assoc]
  rw [Nat.mul_assoc,Nat.mul_comm J t] at hh
  omega

theorem left_eq {J t H : ℕ} (h : offset J t ≤ H) :
    (left J t H:ℝ) = (2:ℝ)^H/(2*b t*X J t) := by
  have e : (M J t:ℝ)*(2*b t*X J t) = 2^offset J t := by
    simp only [offset,M,C,U,X,m,b,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    rw [show t*(6*J+307)+6 = (5+((t*J*2+t*100)+t*4)+((t*J*2+t*100)+t*2))+(1+t+(t*J*2+t*100)) by ring]
    simp only [pow_add,pow_one,mul_assoc]
    norm_num
  rw [eq_div_iff (by have := b_pos t; have := X_pos J t; positivity),
    left,unit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,e,←pow_add,Nat.sub_add_cancel h]

theorem right_eq {J t H : ℕ} (h : offset J t ≤ H) :
    (right J t H:ℝ) = 2*b t*2^(H+(m J t+extra+6)) := by
  have e : (2:ℝ)^depth J t = (2*b t*X J t)*(2*b t*2^(m J t+extra+6)) := by
    simp only [depth,X,m,b,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    rw [show t*(2*J+102)+(2^(t*J)+extra+8) = (1+t+(t*J*2+t*100))+(1+t+(2^(t*J)+extra+6)) by ring]
    simp only [pow_add,pow_one,mul_assoc]
  rw [right,Nat.cast_mul,left_eq h,Nat.cast_pow,Nat.cast_ofNat,e,
    ←mul_assoc,div_mul_cancel₀ _ (by have := b_pos t; have := X_pos J t; positivity),pow_add]
  ring

def block (i k : ℕ) : Finset Nat.Primes := (Ioc i k).subtype Nat.Prime

theorem mem_block {i k : ℕ} {p : Nat.Primes} :
    p ∈ block i k ↔ i < p.val ∧ p.val ≤ k := by
  erw [block,mem_subtype,mem_Ioc]

noncomputable def between (u v : ℝ) : Finset Nat.Primes :=
  ((range (⌊v⌋₊+1)).subtype Nat.Prime).filter fun p => u < (p.val:ℝ)

theorem mem_between {u v : ℝ} {p : Nat.Primes} :
    p ∈ between u v ↔ u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ v := by
  erw [between,mem_filter,mem_subtype,mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff' p.prop.ne_zero,and_comm]

noncomputable def keep (n : ℕ) : ℝ := 1 - 1/(n:ℝ)

def Passed (J t H : ℕ) : Prop :=
  ∀ ⦃u v : ℝ⦄, (left J t H:ℝ) ≤ u → u < v → v ≤ right J t H →
    (keep (m J t))^2 * (log v - log u) - 2/(M J t:ℝ) ≤ ∑ p ∈ between u v, dLog p

end RampWindow.Wide
