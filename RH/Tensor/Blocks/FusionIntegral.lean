module
public import RH.Tensor.Blocks.FusionBlocks
public import RH.Tensor.Blocks.FusionOperator
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.CharP.Basic
@[expose] public section

open Polynomial Finset CyclotomicDigits
namespace FiniteBlocks
variable {R : Type*} [CommRing R] (p : ℕ) (x z : R)

lemma low_vanish (r j i : ℕ) (h : i + r < j) :
    ((nabla p x z)^[r] (X^j)).coeff i = 0 := by
  induction r generalizing i with
  | zero => simp [coeff_X_pow, show i ≠ j by omega]
  | succ r ih =>
    rw [Function.iterate_succ_apply', nabla, add_mul, mul_assoc,
      coeff_add, coeff_add, coeff_derivative, coeff_C_mul, coeff_C_mul, mul_comm (X ^ _),
      coeff_mul_X_pow', ih (i+1) (by omega), ih i (by omega), ih (i-(p-1)) (by omega)]
    simp

lemma sum_terms (r : ℕ) (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R[X]) :
    (nabla p x z)^[r] (∑ i ∈ s, C (a i) * f i) =
      ∑ i ∈ s, C (a i) * (nabla p x z)^[r] (f i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ih, nabla, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, derivative_mul, derivative_C, zero_mul, zero_add]
    exact sum_congr rfl (fun i _ => by ring)

lemma read_coeff (r i : ℕ) (f : R[X]) :
    ((nabla p x z)^[r] f).coeff i =
      ∑ j ∈ range (i+r+1), ((nabla p x z)^[r] (X^j)).coeff i * f.coeff j := by
  have hf := f.as_sum_range_C_mul_X_pow' (n := i+r+1+(f.natDegree+1)) (by omega)
  conv_lhs => rw [hf]
  rw [sum_terms, finsetSum_coeff, sum_range_add]
  have aux : (∑ j ∈ range (f.natDegree+1),
      (C (f.coeff (i+r+1+j)) * (nabla p x z)^[r] (X^(i+r+1+j))).coeff i) = 0 :=
    sum_eq_zero (fun j _ => by rw [coeff_C_mul, low_vanish p x z r _ i (by omega), mul_zero])
  rw [aux, add_zero]
  exact sum_congr rfl (fun j _ => by rw [coeff_C_mul, mul_comm])

noncomputable def block (j i : ℕ) := ((nabla p x z)^[p] (X^j)).coeff i

lemma blocks (b i : ℕ) : ((nabla p x z)^[p*b] 1).coeff i = column p (block p x z) b i := by
  induction b generalizing i with
  | zero => simp [column, coeff_one]
  | succ b ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, read_coeff, column]
    exact sum_congr rfl (fun j _ => by rw [ih]; rfl)

lemma with_map {S : Type*} [CommRing S] (φ : R →+* S) (f : R[X]) (n : ℕ) :
    Polynomial.map φ ((nabla p x z)^[n] f) =
    (nabla p (φ x) (φ z))^[n] (Polynomial.map φ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', nabla, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, map_C, ← derivative_map, ih]

variable [Fact p.Prime]

theorem block_cost (h : (p:R) ∣ x^p-z)
    (j i : ℕ) (hi : i < j+p*(p-1)) : (p:R) ∣ block p x z j i := by
  let I : Ideal R := Ideal.span {(p:R)}
  let φ := Ideal.Quotient.mk I
  have key (u : R) : φ u = 0 ↔ (p:R) ∣ u :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [← key]
  cases subsingleton_or_nontrivial (R ⧸ I) with
  | inl hs => exact Subsingleton.elim ..
  | inr hn =>
    have hp0 : (p : R ⧸ I) = 0 := by rw [← map_natCast φ p]; exact (key _).2 dvd_rfl
    let _ : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
    have eq := (key _).2 h
    rw [map_sub, map_pow, sub_eq_zero] at eq
    rw [block, ← coeff_map, with_map, Polynomial.map_pow, Polynomial.map_X,
      nabla_block p j (φ x) (φ z) eq, ← map_pow, coeff_C_mul_X_pow, ite_eq_right hi.ne]

end FiniteBlocks
