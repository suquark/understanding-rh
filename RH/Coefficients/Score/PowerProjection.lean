module
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Constant coefficients after reduction by two monic polynomials.
The indeterminates keep the two parts of the split separate. All operations
are in free modules over the coefficient ring. -/
@[expose] public noncomputable section
namespace PowerProjection
open Polynomial Finset
variable {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ}

private def f (q : ℕ) (a : R) : R[X] := X^q - C a
private def w (q : ℕ) (a : R) := AdjoinRoot.root (f q a)
private def e (q : ℕ) (a : R) := algebraMap R (AdjoinRoot (f q a))

private lemma mon (hq : q>0) (a : R) : (f q a).Monic :=
  monic_X_pow_sub_C a hq.ne'

private def project (hq : q>0) (a : R) : AdjoinRoot (f q a) →ₗ[R] R :=
  (lcoeff R 0).comp (AdjoinRoot.modByMonicHom (mon hq a))

private lemma relation (q : ℕ) (a : R) : (w q a)^q = e q a a := by
  apply sub_eq_zero.mp
  have aux := AdjoinRoot.eval₂_root (f q a)
  rw [f,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at aux
  exact aux

private lemma project_mul (hq : q>0) (a b : R) (t : AdjoinRoot (f q a)) :
    project hq a (e q a b * t) = b * project hq a t := by
  rw [e,←Algebra.smul_def,map_smul,smul_eq_mul]

private lemma project_power (hq : q>0) (a : R) (n : ℕ) :
    project hq a ((w q a)^n) = if q ∣ n then a^(n/q) else 0 := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have eq : (w q a)^n=e q a (a^(n/q)) * (w q a)^(n%q) := by
      rw [map_pow,←relation,←pow_mul,←pow_add,Nat.div_add_mod]
    have rem : (X^(n%q) : R[X]) %ₘ (f q a)=X^(n%q) := by
      apply (modByMonic_eq_self_iff (mon hq a)).mpr
      rw [degree_X_pow,f,degree_X_pow_sub_C hq]
      exact_mod_cast Nat.mod_lt _ hq
    rw [eq,project_mul,project,LinearMap.comp_apply,lcoeff_apply,w,←AdjoinRoot.mk_X,
      ←map_pow,AdjoinRoot.modByMonicHom_mk,rem,coeff_X_pow]
    by_cases hv : n%q=0 <;> simp [hv,Nat.dvd_iff_mod_eq_zero,eq_comm]

/-- Constant coefficient of the remainder of (-A)^i modulo A^q-a. -/
def factor (q : ℕ) (a : R) (i : ℕ) := if q ∣ i then (-1:R)^i*a^(i/q) else 0

private lemma project_term (hq : q>0) (a b : R) (i : ℕ) :
    project hq a ((-w q a)^i * e q a b) = factor q a i * b := by
  rw [neg_eq_neg_one_mul,mul_pow,←map_one (e q a),←map_neg,←map_pow,mul_comm _ (e q a b)]
  rw [project_mul,project_mul,project_power,factor]
  split <;> ring

/-- Constant coefficient in both variables after reducing (x-A-B)^n. -/
def read (q n : ℕ) (x a b : R) :=
  ∑ j ∈ range (n+1), factor q b j *
      (∑ i ∈ range (n-j+1), factor q a i * (x^(n-j-i)*↑((n-j).choose i))) * ↑(n.choose j)

private lemma projection (hq : q>0) (n : ℕ) (x a b : R) :
    let B := e q a b
    let v := e q B (e q a x - w q a) - w q B
    project hq a (project hq B (v^n)) = read q n x a b := by
  intro B v
  unfold v
  rw [sub_eq_neg_add,add_pow,map_sum,map_sum,read]
  apply sum_congr rfl
  intro j _
  rw [←map_pow,←map_natCast (e q B),mul_assoc,←map_mul,project_term,
    sub_eq_neg_add (e q a x),add_pow]
  have hj : factor q B j=e q a (factor q b j) := by
    unfold B factor
    split <;> simp
  rw [hj,mul_assoc,project_mul,←map_natCast (e q a),mul_comm _ (e q a _),project_mul,
      map_sum]
  rw [mul_comm ((n.choose j):R)]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [←map_pow,←map_natCast (e q a),mul_assoc,←map_mul,project_term]

private lemma nilpotent [hp : Fact p.Prime] (s : ℕ) (x u v : R)
    (he : (p:R) ∣ x^(p^s)-(u^(p^s)+v^(p^s))) : (p:R) ∣ (x-u-v)^(p^s) := by
  let I : Ideal R := Ideal.span {(p:R)}
  let f : R →+* R ⧸ I := Ideal.Quotient.mk I
  have criterion (a : R) : f a = 0 ↔ (p:R) ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  apply (criterion _).mp
  cases subsingleton_or_nontrivial (R ⧸ I) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    let _ : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
      rw [←map_natCast f]; exact (criterion _).mpr (dvd_refl _)
    have aux := (criterion _).mpr he
    rw [map_sub,map_add,map_pow,map_pow,map_pow] at aux
    rw [map_pow,map_sub,map_sub,sub_pow_char_pow,sub_pow_char_pow,sub_sub,aux]

private lemma divided (n q p : ℕ) (u : R) (h : (p:R) ∣ u^q) :
    (p:R)^(n/q) ∣ u^n := by
  refine (pow_dvd_pow_of_dvd h (n/q)).trans ?_
  rw [←pow_mul]
  exact pow_dvd_pow _ (Nat.mul_div_le _ _)

private lemma project_dvd (hq : q>0) (a : R) (y : AdjoinRoot (f q a)) (d : ℕ)
    (h : (d:AdjoinRoot (f q a)) ∣ y) : (d:R) ∣ project hq a y := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, by rw [←map_natCast (e q a),project_mul]⟩

theorem read_dvd [hp : Fact p.Prime] (s n : ℕ) (x a b : R)
    (he : (p:R) ∣ x^(p^s)-(a+b)) : (p:R)^(n/(p^s)) ∣ read (p^s) n x a b := by
  let q := p^s
  have hq : q>0 := pow_pos hp.out.pos s
  let B := e q a b
  let X := e q B (e q a x)
  let A := e q B (w q a)
  let Y := w q B
  have hnil : (p : AdjoinRoot (f q B)) ∣ (X-A-Y)^q := by
    apply nilpotent s
    have h := _root_.map_dvd (e q B) (_root_.map_dvd (e q a) he)
    change _ ∣ _ at h
    change _ ∣ X^q-(A^q+Y^q)
    rw [show A^q=e q B (e q a a) by unfold A; rw [←map_pow,relation],
      show Y^q=e q B B from relation _ _]
    simpa only [map_natCast,map_sub,map_add,map_pow] using h
  rw [←projection hq,←Nat.cast_pow]
  apply project_dvd
  apply project_dvd
  rw [Nat.cast_pow,map_sub]
  exact divided _ _ _ _ hnil

private lemma project_shift {a : R} (hq : q>0) (n : ℕ) (v : AdjoinRoot (f q a))
    (u : R) : project hq a ((e q a u+v)^n) =
      ∑ j ∈ range (n+1), u^j * project hq a (v^(n-j)) * ↑(n.choose j) := by
  rw [add_pow,map_sum]
  apply sum_congr rfl
  intro j _
  rw [←map_pow,mul_comm _ (↑(n.choose j):AdjoinRoot (f q a)),←map_natCast (e q a),project_mul,
      project_mul,mul_comm]

theorem read_shift (hq : q>0) (n : ℕ) (x a b u : R) :
    read q n (x+u) a b = ∑ j ∈ range (n+1), u^j * read q (n-j) x a b * ↑(n.choose j) := by
  simp only [← projection hq]
  rw [map_add,add_comm,add_sub_assoc,map_add,add_sub_assoc,project_shift hq,map_sum]
  apply sum_congr rfl
  intro j _
  rw [←map_pow,mul_comm _ (↑(n.choose j):AdjoinRoot (f q a)),←map_natCast (e q a),project_mul,
      project_mul,mul_comm]

end PowerProjection
end
