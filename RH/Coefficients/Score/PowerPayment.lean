module
public import RH.Coefficients.Score.PowerProjection
public import RH.Coefficients.Score.Pay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Bound the cost of each coefficient after substituting a split signal.
The first summand has score zero. The other is determined by the integer sum. -/
@[expose] public noncomputable section
namespace PowerProjection
open Polynomial Finset
variable {p : ℕ}

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Score
section Payment
variable {R K L Y : Type} [CommRing R] [Field K]
variable {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}

private lemma scalar_zero (hs : D.Scalar t P H) (ρ : Y → ℝ) (x : L → R) :
    payable D P t ρ 0 (Signal.C x) := by
  classical
  intro l i
  rw [Signal.atLabel_C,MvPolynomial.lcoeff_apply,MvPolynomial.coeff_C]
  split
  · subst i
    simpa using hs.integral (x l)
  · rw [map_zero]; exact (Real.exp_pos _).le

private def atRow (a : Signal R L Y) : (L → R)[X] →+* Signal R L Y :=
  eval₂RingHom Signal.C.toRingHom a

private lemma atRow_C (a : Signal R L Y) (x : L → R) : atRow a (C x)=Signal.C x :=
  eval₂_C _ _

private lemma atRow_X (a : Signal R L Y) : atRow a X=a := eval₂_X _ _

private lemma subst_zero (hs : D.Scalar t P H) (ρ : Y → ℝ) (a : Signal R L Y)
    (ha : payable D P t ρ 0 a) (f : (L → R)[X]) :
    payable D P t ρ 0 (atRow a f) := by
  rw [as_sum_range_C_mul_X_pow f,map_sum]
  apply payable.sum hs.ultra
  intro i _
  rw [map_mul,map_pow,atRow_C,atRow_X]
  simpa using (scalar_zero hs ρ (f.coeff i)).mul hs.ultra (ha.pow hs.ultra i)

private lemma map_read {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (q n : ℕ) (x a b : A) :
    φ (read q n x a b) = read q n (φ x) (φ a) (φ b) := by
  simp [read,factor,apply_ite φ]

private lemma substitution_dvd [hp : Fact p.Prime] (hs : D.Scalar t P H) (ρ : Y → ℝ)
    (n : ℕ) (x : L → R) (a b : Signal R L Y) (ha : payable D P t ρ 0 a)
    (he : a+b=Signal.C x) (hx : ∀ l, (p:R) ∣ x l^p-x l) :
    ∃ z : Signal R L Y, payable D P t ρ 0 z ∧
      read p n (Signal.C x) a b = (p:Signal R L Y)^(n/p)*z := by
  have hd : (p:L → R) ∣ x^p-x := by
    choose w hw using hx
    exact ⟨w,funext hw⟩
  have he' : (p:(L → R)[X]) ∣ (C x)^(p^1) - (X+(C x-X)) := by
    simpa using _root_.map_dvd (C : (L → R) →+* (L → R)[X]) hd
  obtain ⟨f,hf⟩ := read_dvd 1 n (C x) X (C x-X) he'
  refine ⟨_,subst_zero hs ρ a ha f,?_⟩
  have eq := congrArg (atRow a) hf
  rw [map_read,atRow_C,map_sub,atRow_C,atRow_X,pow_one,map_mul,map_pow,map_natCast,←he,
      add_sub_cancel_left,he] at eq
  exact eq

private lemma floor_rate [hp : Fact p.Prime] (n : ℕ) :
    ((n:ℝ)-((p:ℝ)-1))*((p-1:ℝ)/(p:ℝ)^2) ≤ ((n/p:ℕ):ℝ) := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : (n:ℝ)-((p:ℝ)-1) ≤ (p:ℝ)*((n/p:ℕ):ℝ) := by
    have hl : (n:ℝ)+1 ≤ (p:ℝ)*((n/p:ℕ):ℝ)+p := by
      exact_mod_cast (show n+1 ≤ p*(n/p)+p by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp.out.pos
        omega)
    linarith
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right hn (by linarith : (0:ℝ)≤p-1)) ?_
  nlinarith [show (0:ℝ) ≤ (p:ℝ)*((n/p:ℕ):ℝ) by positivity]

private lemma p_paid [hp : Fact p.Prime] [CharZero K] (hs : D.Scalar t P H)
    (ρ : Y → ℝ) (n : ℕ) :
    payable D P t ρ (((n:ℝ)-((p:ℝ)-1))*D.beta)
      ((p:Signal R L Y)^(n/p)) := by
  classical
  intro l i
  rw [map_pow,map_natCast,←map_natCast (MvPolynomial.C (σ:=Y) (R:=K)),← map_pow,
    MvPolynomial.lcoeff_apply,MvPolynomial.coeff_C]
  split
  · subst i
    rw [cost_zero,zero_sub,map_pow,← Real.log_le_iff_le_exp
      (pow_pos (P.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)) _),Real.log_pow,hs.hot]
    have cpos : 0 < D.c * Real.log p / t :=
      div_pos (mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt))) hs.pos
    rw [LocalData.beta]
    linear_combination mul_le_mul_of_nonneg_right (floor_rate (p:=p) n) cpos.le
  · rw [map_zero]; exact (Real.exp_pos _).le

theorem read_payable [hp : Fact p.Prime] [CharZero K] (hs : D.Scalar t P H)
    (ρ : Y → ℝ) (n : ℕ) (x : L → R) (a b : Signal R L Y) (ha : payable D P t ρ 0 a)
    (he : a+b=Signal.C x) (hx : ∀ l, (p:R) ∣ x l^p-x l) :
    payable D P t ρ (((n:ℝ)-((p:ℝ)-1))*D.beta) (read p n (Signal.C x) a b) := by
  obtain ⟨z,hz,eq⟩ := substitution_dvd hs ρ n x a b ha he hx
  rw [eq]
  simpa using (p_paid (L:=L) hs ρ n).mul hs.ultra hz

def shifted (p n r : ℕ) (x a b : R) :=
  if r ≤ n then (-1:R)^r * ↑(n.choose r) * read p (n-r) x a b else 0

private lemma nat_free (hs : D.Scalar t P H) (ρ : Y → ℝ) (n : ℕ) :
    payable D P t ρ 0 (n:Signal R L Y) := by
  have h := scalar_zero hs ρ (n:L → R)
  simpa using h

theorem shifted_payable [hp : Fact p.Prime] [CharZero K]
    (hs : D.Scalar t P H) (ρ : Y → ℝ) (x : L → R)
    (a b : Signal R L Y) (ha : payable D P t ρ 0 a)
    (he : a+b=Signal.C x) (u : Y) (hρ : ρ u = D.beta)
    (hx : ∀ l, (p:R) ∣ x l ^ p - x l) (n r : ℕ) :
    payable D P t ρ (((n:ℝ)-r-((p:ℝ)-1))*D.beta)
      (shifted p n r (Signal.C x - Signal.var u) a b) := by
  by_cases hr : r ≤ n
  · have hsign : payable D P t ρ 0 ((-1:Signal R L Y)^r * (n.choose r:Signal R L Y)) := by
      simpa using (((nat_free (L:=L) hs ρ 1).neg.pow hs.ultra r).mul hs.ultra
        (nat_free (L:=L) hs ρ (n.choose r)))
    rw [shifted,ite_eq_left hr,sub_eq_add_neg (Signal.C x),read_shift hp.out.pos,mul_sum]
    apply payable.sum hs.ultra
    intro j hj
    have row : payable D P t ρ D.beta (Signal.var u : Signal R L Y) := payable.var _ hρ
    have c := hsign.mul hs.ultra (((row.neg.pow hs.ultra j).mul hs.ultra
      (read_payable hs ρ (n-r-j) x a b ha he hx)).mul hs.ultra
      (nat_free hs ρ ((n-r).choose j)))
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hj)),Nat.cast_sub hr] at c
    convert c using 1
    ring
  · rw [shifted,ite_eq_right hr]; exact payable.zero

end Payment
end PowerProjection
end
