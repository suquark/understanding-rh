import Supplement.Sector.TicketBill
import RH.Primes.Bands.BinaryIntervalsCells
import RH.Digits.Parameters.BinaryComputeInput
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The program uses a single power of two. Only the actual
endpoints and the crossings of the retained wires need clearing. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes Disk.Binary
open UniformDigits UniformDigits.Whole.End UniformDigits.BinaryCompute UniformDigits.BinomialRead
open TicketAmounts
namespace TicketAmounts

private lemma div_nat (x : ℚ) {n : ℕ} (h : 0 < n) :
    (x/n).den ∣ x.den*n := by
  rw [div_eq_mul_inv]
  simpa [Rat.den_inv,h.ne'] using Rat.mul_den_dvd x (n:ℚ)⁻¹

private lemma shift {a : ℤ} {t : ℕ} (h : -(t:ℤ) ≤ a) :
    ((2:ℚ)^a).den ∣ b t := by
  cases a with
  | ofNat j => simp [Rat.den_pow]
  | negSucc j =>
    rw [zpow_negSucc]
    norm_num [Rat.den_inv,Rat.num_pow]
    exact Nat.pow_dvd_pow _ (by omega)

private lemma node (J t i : ℕ) : (Intervals.edge J t i).den ∣ C J t := by
  apply (Rat.add_den_dvd (1:ℚ) ((i:ℚ)/C J t)).trans
  simpa using div_nat i (C_pos J t)

private lemma early {J t H : ℕ} (hJ : 100000 ≤ J)
    (ht : OneParameters.threshold J ≤ t) (hH : 20*J*t ≤ H) :
    (b t * C J t) * (2*m J t) ∣ 2^H := by
  have eq : (b t * C J t) * (2*m J t) = 2^(1+(3*J+105)*t) := by
    unfold C X m b
    simp only [←pow_mul]
    rw [show 1+(3*J+105)*t = t+(t*(J*2)+t*100+t*4)+(1+t*J) by ring]
    simp only [pow_add,pow_one,Nat.mul_assoc]
  rw [eq]
  apply Nat.pow_dvd_pow
  have ht' : 200 ≤ t := le_trans (le_max_left _ _) ht
  nlinarith [Nat.mul_le_mul_right t hJ]

private lemma late {J t H : ℕ} (hJ : 100000 ≤ J)
    (ht : OneParameters.threshold J ≤ t) (hH : 20*J*t ≤ H) :
    32*m J t*b t^3 ∣ 2^H := by
  have eq : 32*m J t*b t^3 = 2^(5+t*J+t*3) := by
    unfold m b
    rw [←pow_mul,←pow_mul,pow_add,pow_add]
    rfl
  rw [eq]
  apply Nat.pow_dvd_pow
  have ht' : 200 ≤ t := le_trans (le_max_left _ _) ht
  nlinarith [Nat.mul_le_mul_right t hJ]

private lemma mul_int {x : ℚ} {D : ℕ} (n : ℕ) (h : x.den ∣ D) :
    ((n:ℚ)*x).den ∣ D := by
  apply (Rat.mul_den_dvd _ _).trans
  simpa using h

variable {J t : ℕ} (hJ : 100000 ≤ J) (ht : OneParameters.threshold J ≤ t)
    (e : Fin (C J t) → ℤ) (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t)

include he in
theorem endpoints {H : ℕ} (hH : 20*J*t ≤ H) (n : ℕ)
    (i : BinaryAngles.Idx (input hJ ht) n)
    (z : ↥(cells (input hJ ht) n (Intervals.gridTable J t e 1) i)) :
    z.val.1.den ∣ 2^H ∧ z.val.2.den ∣ 2^H := by
  rcases z with ⟨p,hp⟩
  simp only [cells] at hp
  split at hp
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have aux (k : ℕ) : ((2:ℚ)^(e q)*Intervals.edge J t k/(2*m J t)).den ∣ 2^H := by
      rw [show 2*(m J t:ℚ) = ((2*m J t:ℕ):ℚ) by push_cast; rfl]
      have hm := Disk.Binary.m_pos J t
      exact (div_nat _ (show 0 < 2*m J t by positivity)).trans
        ((Nat.mul_dvd_mul_right ((Rat.mul_den_dvd _ _).trans
          (Nat.mul_dvd_mul (shift (he q).1) (node J t k))) _).trans (early hJ ht hH))
    simp only [Intervals.gridPair,mul_one,div_one]
    exact ⟨aux q.val,aux (q.val+1)⟩
  · replace hp := Finset.mem_singleton.mp hp
    subst p
    have hn : 0 < 32*m J t*b t^3 := by
      have := Disk.Binary.m_pos J t
      have := Disk.Binary.b_pos t
      positivity
    have hd := (div_nat 1 hn).trans (by simpa using late hJ ht hH : (1:ℚ).den * _ ∣ 2^H)
    simp only [one_div,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hd
    have hh := mul_int 2 hd
    norm_num only [Nat.cast_ofNat] at hh
    exact ⟨hd,hh⟩

include he in
theorem right_endpoint {H : ℕ} (hH : 20*J*t ≤ H) (n : ℕ)
    (i : BinaryAngles.Idx (input hJ ht) n)
    (z : ↥(cells (input hJ ht) n (Intervals.gridTable J t e 1) i)) :
    (top (input hJ ht) n (Intervals.gridTable J t e 1) i z).den ∣ 2^H := by
  have hz := (endpoints hJ ht e he hH n i z).2
  unfold top
  apply (Rat.mul_den_dvd _ _).trans
  simpa [Rat.den_pow] using hz


private lemma aux_clear {H s h : ℕ} (hh : h ≠ 0) {l r : ℚ}
    (hl : l.den ∣ 2^H) (hr : r.den ∣ 2^H) :
    (shapeAt s h l r).retained.ξ.den ∣ denominator H := by
  have hp : (0:ℚ)<h := by exact_mod_cast Nat.pos_of_ne_zero hh
  have hv : (shapeAt s h l r).retained.ξ = (min (2*l) r + r)/2 := by
    unfold Shape.ξ Shape.span Shape.retained shapeAt
    dsimp
    rw [show (s:ℚ)+h-(s-h) = 2*h by ring,
      show 2*(h*l)=h*(2*l) by ring, ← mul_min_of_nonneg _ _ hp.le]
    field_simp
  have hm : (min (2*l) r).den ∣ 2^H := by
    rcases le_total (2*l) r with h|h
    · rw [min_eq_left h]
      simpa using mul_int 2 hl
    · rw [min_eq_right h]; exact hr
  rw [hv]
  have hd := (Rat.add_den_dvd_lcm (min (2*l) r) r).trans (Nat.lcm_dvd hm hr)
  have ha := (div_nat (min (2*l) r+r) (show 0 < 2 by decide)).trans
    (Nat.mul_dvd_mul_right hd 2)
  rw [←pow_succ] at ha
  norm_num only [Nat.cast_ofNat] at ha
  exact ha.trans (Nat.pow_dvd_pow _ (by omega))

theorem exact_high (H : ℕ) : (highShape H).front.den = denominator H := by
  have h : (highShape H).front = (((2^(H+6):ℕ):ℚ))⁻¹ := by
    simp [highShape,div_eq_mul_inv,pow_add,mul_comm]
  rw [h,Rat.den_inv]
  simp [denominator]

private lemma high_clear (H : ℕ) : (highShape H).retained.ξ.den ∣ denominator H := by
  have h : (highShape H).retained.ξ = (8:ℕ)*(highShape H).front := by
    have hi : 0 < (1/(2:ℚ)^H)/64 := by positivity
    simp only [Shape.ξ,Shape.span,Shape.retained,highShape,
      min_eq_right (show 1/(2:ℚ)^H/64 ≤ 2*(1/(2:ℚ)^H/64) by linarith)]
    norm_num;ring
  rw [h]
  exact mul_int 8 (dvd_of_eq (exact_high H))

include he in
theorem direct_scale {H : ℕ} (hH : 20*J*t ≤ H) (n w : ℕ) :
    Cleared (input hJ ht) n (Intervals.gridTable J t e 1) H w := by
  rintro ⟨⟨i,j⟩|p,z⟩
  · have hl := (endpoints hJ ht e he hH n i z).1
    have hr := right_endpoint hJ ht e he hH n i z
    let v := input hJ ht
    let l : ℚ := 2^j.val*z.val.1
    have hl' : l.den ∣ 2^H :=
      (Rat.mul_den_dvd _ _).trans (by simp [Rat.den_pow,hl])
    have hh : v.m^10 ≠ 0 := pow_ne_zero _ (Disk.Binary.m_pos J t).ne'
    have h := aux_clear (s := 32*v.m) hh hl' hr
    push_cast at h
    exact h
  · exact high_clear H
end TicketAmounts
