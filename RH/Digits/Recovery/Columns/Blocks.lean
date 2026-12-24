module
public import RH.Digits.Recovery.Columns.Weights
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

/-! A single relation between dyadic powers for each row suffices.
Quotients use that relation. Only the bounded remainder uses X+X². -/

variable {I : Type} {S : I → Prop} {a w c : I → ℝ} {E : ℝ}

structure Compatible (S : I → Prop) (a w c : I → ℝ) (E : ℝ) : Prop where
  inhabited : ∃ i, S i
  positive : ∀ i, S i → 0 < a i ∧ 0 < w i
  part : ∀ i, S i → a i ≤ c i
  neighbor : ∀ i, S i → ∃ j, S j ∧ ∃ u v : ℕ,
    2^u * a i ≤ E ∧ 2^v * a j ≤ 2^u * c i ∧ 2^u * w i < 2^v * w j

variable {f : I → Poly I} {z : ZMod 2}

private lemma dyadic (x : ZMod 2) (u : ℕ) : x^(2^u) = x := by
  induction u with
  | zero => simp
  | succ u ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma pair_face {i j : I} (hi : f i = C z + X i) (hj : f j = C z + X j)
    {u v : ℕ} (hw : (2:ℝ)^u * w i < 2^v * w j) :
    IsFace w ((2:ℝ)^u * w i)
      (bind₁ f ((X i)^(2^u)+(X j)^(2^v))) ((X i)^(2^u)) := by
  rw [map_add, map_pow, map_pow, bind₁_X_right, bind₁_X_right, hi, hj,
    add_pow_char_pow _ _ 2 u, add_pow_char_pow _ _ 2 v,
    ←map_pow, ←map_pow, dyadic, dyadic, add_add_add_comm, CharTwo.add_self_eq_zero,zero_add]
  have h (p : I) (r : ℕ) : IsFace w ((2:ℝ)^r*w p) ((X p:Poly I)^(2^r)) (X p^(2^r)) := by
    simpa [nsmul_eq_mul] using (IsFace.var (K:=(ZMod 2)) w p).pow (2^r)
  simpa using (h i u).add ((h j v).zero_lower hw)

private lemma pair_pay {i j : I} (hi : S i) (hj : S j) {u v : ℕ}
    {d : ℝ} (hau : (2:ℝ)^u * a i ≤ d) (hav : (2:ℝ)^v * a j ≤ d) :
    Pay S a d ((X i)^(2^u)+(X j)^(2^v)) := by
  apply Pay.add
  · exact ((Pay.var S a i hi).pow (2^u)).mono (by simpa [nsmul_eq_mul] using hau)
  · exact ((Pay.var S a j hj).pow (2^v)).mono (by simpa [nsmul_eq_mul] using hav)

theorem Compatible.single (h : Compatible S a w c E) (i : I) (hi : S i) (n : ℕ) :
    ∃ P : Poly I, Pay S a ((n:ℝ)*c i + E) P ∧
      ∀ (f : I → Poly I) (z : ZMod 2), (∀ k, S k → f k = C z + X k) →
        IsFace w ((n:ℝ)*w i) (bind₁ f P) (X i^n) := by
  obtain ⟨j,hj,u,v,hE,hc,hw⟩ := h.neighbor i hi
  obtain ⟨ha,hb⟩ := h.positive i hi
  let q := n / 2^u
  let r := n % 2^u
  have hr : (r:ℝ) ≤ 2^u := by
    exact_mod_cast (Nat.mod_lt n (show (0:ℕ)<2^u by positivity)).le
  have hm : 2^u*q + r = n := Nat.div_add_mod n (2^u)
  have hn : (2:ℝ)^u*q+r = n := by exact_mod_cast hm
  let T := (X i:Poly I)^(2^u)+(X j)^(2^v)
  let U := (X i:Poly I)^(2^0)+(X i)^(2^1)
  refine ⟨T^q * U^r, ?_, ?_⟩
  · have ht : Pay S a ((2:ℝ)^u*c i) T :=
      pair_pay hi hj (mul_le_mul_of_nonneg_left (h.part i hi) (by positivity)) hc
    have hu : Pay S a (2*a i) U :=
      pair_pay (u:=0) (v:=1) hi hi (by simp; linarith) (by simp)
    apply ((ht.pow q).mul (hu.pow r)).mono
    simp only [nsmul_eq_mul, ← hn]
    linarith only [(mul_le_mul_of_nonneg_right hr ha.le).trans hE,
      mul_le_mul_of_nonneg_left (h.part i hi) (Nat.cast_nonneg r)]
  · intro f z hf
    have ht : IsFace w ((2:ℝ)^u*w i) (bind₁ f T) (X i^(2^u)) :=
      pair_face (hf i hi) (hf j hj) hw
    have hu : IsFace w (w i) (bind₁ f U) (X i) := by
      simpa [U] using pair_face (u:=0) (v:=1) (w:=w) (hf i hi) (hf i hi) (by simp; linarith)
    rw [map_mul, map_pow, map_pow]
    have he := (ht.pow q).mul (hu.pow r)
    rw [←pow_mul, ←pow_add,hm,nsmul_eq_mul,nsmul_eq_mul,
      show (q:ℝ)*(2^u*w i)+r*w i = n*w i by rw [←hn]; ring] at he
    exact he

end UniformDigits.BinomialRead.Columns
end
