module

public import RH.Tensor.Crossing.Powers
public import RH.Tensor.Crossing.Degrees
public import RH.Tensor.Crossing.Readers
public import RH.Tensor.Crossing.Coefficients

/-! The internal label is a partition and one power on the left.
Independent shifts on the two sides preserve this factorization. -/
@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open MvPolynomial Finset

namespace Crossing

abbrev Channel (B : ℕ) := ↥(states B) × Fin (B+1)

lemma card_channel (B : ℕ) :
    Fintype.card (Channel B) = population B * (B+1) := by
  simp [Channel,population]

variable {N P M B : ℕ}

/-- The coefficient of z^i after multiplying the input polynomial by z^s. -/
def moved (s : ℕ) (u : ℕ → ℤ) (i : ℕ) : ℤ := if s ≤ i then u (i-s) else 0

def cutLeft (l : Exp N → Exp N → ℕ) (a x : Exp N) (t : Channel B) : ℤ :=
  moved (l a x) (coeffL t.1 a x) t.2.val

def cutRight (r : Exp N → Exp N → ℕ) (b y : Exp N) (t : Channel B) : ℤ :=
  ∑ i : Fin (B+1), prefixEntry (N^2) (B-i.val) *
    moved (weight t.1+t.2.val) (moved (r b y) (coeffR t.1 b y)) i.val

theorem cut (bound : B ≤ Fintype.card (Side N)^2)
    (l r : Exp N → Exp N → ℕ) (a x b y : Exp N) :
    (∑ k : Fin (B+1), (Polynomial.X^(l a x + r b y) * entry a x b y).coeff k.val) =
      ∑ t : Channel B, cutLeft l a x t * cutRight r b y t := by
  obtain ⟨u,v,hu,hv,h⟩ := entry_explicit N
  let U (p : State) (a x : Exp N) := Polynomial.X^(l a x) * u p a x
  let V (p : State) (b y : Exp N) := Polynomial.X^(r b y) * v p b y
  let all := states (((Fintype.card (Side N))^2 : ℕ) : ℤ)
  have shifted : (1-Polynomial.X)^(N^2) * (Polynomial.X^(l a x+r b y) * entry a x b y) =
      ∑ p ∈ all, Polynomial.X^weight p * (U p a x * V p b y) := by
    rw [mul_left_comm,h,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold U V
    rw [pow_add]
    ac_rfl
  rw [low_sum B (N^2),shifted]
  conv_lhs => simp only [Polynomial.finsetSum_coeff,mul_sum]
  rw [sum_comm]
  have sub : states B ⊆ all := fun p hp => mem_states_nat.mpr ((mem_states_nat.mp hp).trans bound)
  rw [← sum_subset sub (fun p _ hp => sum_eq_zero fun i _ => by
    have hB : B < weight p := lt_of_not_ge fun e => hp (mem_states_nat.mpr e)
    simp [Polynomial.coeff_X_pow_mul',show ¬ weight p ≤ i.val by omega]),
    ← sum_attach, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => (convolve _ _ _ _ _).trans ?_
  simp only [cutLeft,cutRight,U,V,moved,Polynomial.coeff_X_pow_mul',hu,hv]

def padLeft (a y : Exp N) : ℕ := N - (a.degree + y.degree)
def padRight (b x : Exp N) : ℕ := N+1 - (b.degree + x.degree)

theorem both (size : P + M = 2*N) (enough : 2*N ≤ Fintype.card (Side N)^2)
    (a x b y : Exp N) (ha : a.degree + y.degree ≤ N) (hb : b.degree + x.degree ≤ N) :
    (mat N).coeff (a.sumElim b) * (mat N).coeff (x.sumElim y) =
      (∑ t : Channel P, cutLeft 0 a x t * cutRight 0 b y t) +
        ∑ t : Channel M, cutLeft padLeft a y t * cutRight padRight b x t := by
  rw [← eval_one,
    ← cut ((show P ≤ 2*N by omega).trans enough) 0 0 a x b y,
    ← cut ((show M ≤ 2*N by omega).trans enough) padLeft padRight a y b x]
  simp only [Pi.zero_apply,Nat.zero_add,pow_zero,one_mul]
  unfold padLeft padRight
  exact eval_sides (by omega) (reversal a x b y)

open Pairing

/-- On the first cut, pair the two left and the two right tests.
On the second cut, pair the right test of each wire with the left test of the other. -/
def firstRow (H E : ℕ) (x : ↥(states H)) (a : ↥(states E)) : Channel P → ℤ :=
  leg (Direct.left (H+E) E a) (Direct.left (H+E) H x) (cutLeft 0)

def firstCol (H E : ℕ) (y : ↥(states H)) (b : ↥(states E)) : Channel P → ℤ :=
  leg (Direct.right (H+E) E b) (Direct.right (H+E) H y) (cutRight 0)

def secondRow (H E : ℕ) (x : ↥(states H)) (b : ↥(states E)) : Channel M → ℤ :=
  leg (Direct.right (H+E) E b) (Direct.left (H+E) H x) (cutRight padRight)

def secondCol (H E : ℕ) (y : ↥(states H)) (a : ↥(states E)) : Channel M → ℤ :=
  leg (Direct.left (H+E) E a) (Direct.right (H+E) H y) (cutLeft padLeft)

theorem integral_eq (H E P M : ℕ) (he : P+M = 2*(H+E))
    (x y : ↥(states H)) (a b : ↥(states E)) :
    (if x = y then 1 else 0) * (if a = b then 1 else 0) =
      (∑ i : Channel P, firstRow H E x a i * firstCol H E y b i) +
       ∑ j : Channel M, secondRow H E x b j * secondCol H E y a j := by
  have big : 2*(H+E) ≤ Fintype.card (Side (H+E)) ^2 := by
    simp only [Side,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact Nat.le_self_pow (by decide) _
  refine on_legs (Nat.le_add_right H E) (Nat.le_add_left E H)
    (I:=Channel P) (J:=Channel M) (cutLeft 0) (cutRight 0) (cutLeft padLeft) (cutRight padRight)
    ?_ x y a b
  intro K Q a x b y ha hx hb hy
  have t := both he big a x b y (by omega) (by omega)
  rw [flat,flat] at t
  exact t

end Crossing

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
