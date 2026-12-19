module
public import RH.Finite.Bisection
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
open Real

/-- Strict comparison puts an exact interior grid point at the upper end. -/
def narrow (y : ℚ) (k j : ℕ) (l u : ℚ) : ℚ × ℚ :=
  let d := (u-l)/2^j
  let a := FiniteCut.digits (fun i => (l + i*d)^k < y) j 0
  (l+a*d,l+a.succ*d)

private lemma narrow_bounds {s : ℝ} {y : ℚ} {k : ℕ} (hs : 0 < s) (hy : s^k = y)
    (hk : 0 < k) (j : ℕ) {l u : ℚ} (hl : 0 < l) (lo : (l:ℝ) ≤ s) (hi : s ≤ u) :
    let p := narrow y k j l u
    l ≤ p.1 ∧ (p.1 : ℝ) ≤ s ∧ s ≤ p.2 ∧ p.2-p.1 = (u-l)/2^j := by
  let d := (u-l)/2^j
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (Rat.cast_le.mp (lo.trans hi))) (by positivity)
  let P (i : ℕ) := (l + i*d)^k < y
  have test (i : ℕ) : P i ↔ ((l + i*d:ℚ):ℝ) < s := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) hs.le hk.ne',hy,← Rat.cast_pow,Rat.cast_lt]
  have right : ¬ P (2^j) := by
    rw [test, Nat.cast_pow, Nat.cast_ofNat,show l+2^j*d=u by unfold d; field_simp; ring]
    exact not_lt.mpr hi
  obtain ⟨low,high⟩ := FiniteCut.border P j right
  let i := FiniteCut.digits P j 0
  refine ⟨le_add_of_nonneg_right (by positivity),?_,?_,?_⟩
  · by_cases e : i = 0
    · change ((l+i*d:ℚ):ℝ) ≤ s
      simpa [e] using lo
    exact ((test i).mp (low e)).le
  · exact le_of_not_gt (mt (test (i+1)).mpr high)
  · dsimp only [narrow,d]
    rw [Nat.cast_succ]
    ring

def bracket (y : ℚ) (k : ℕ) (η : ℚ) : ℚ × ℚ :=
  let l := min y 1
  let u := max y 1
  let j := Nat.log 2 ⌈(u-l)/(η*l)⌉₊ + 1
  narrow y k j l u

theorem bracket_bounds {s : ℝ} {y : ℚ} {k : ℕ} (hs : 0 < s) (hy : s^k = y)
    (hk : 0 < k) {η : ℚ} (he : 0 < η) :
    let p := bracket y k η
    0 < p.1 ∧ (p.1 : ℝ) ≤ s ∧ s ≤ p.2 ∧ p.2 ≤ (1+η)*p.1 := by
  let l := min y 1
  let u := max y 1
  let j := Nat.log 2 ⌈(u-l)/(η*l)⌉₊ + 1
  have hy' : 0 < y := Rat.cast_pos.mp (show (0:ℝ) < y by rw [← hy]; exact pow_pos hs k)
  have hl : 0 < l := lt_min hy' one_pos
  have hs' : (l:ℝ) ≤ s ∧ s ≤ u := by
    unfold l u
    rw [Rat.cast_min,Rat.cast_max,Rat.cast_one,← hy]
    rcases le_total s 1 with le|ge
    · exact ⟨min_le_of_left_le (pow_le_of_le_one hs.le le hk.ne'),le_max_of_le_right le⟩
    exact ⟨min_le_of_right_le ge,le_max_of_le_left (le_self_pow₀ ge hk.ne')⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := narrow_bounds hs hy hk j hl hs'.1 hs'.2
  refine ⟨hl.trans_le h₁,h₂,h₃,?_⟩
  have bound : (u-l)/(η*l) ≤ 2^j :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      ⌈(u-l)/(η*l)⌉₊).le)
  have tiny : (u-l)/2^j ≤ η*l := by
    rw [div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ (mul_pos he hl)).mp bound).trans_eq (mul_comm _ _)
  change (narrow y k j l u).2 ≤ (1+η)*(narrow y k j l u).1
  linarith only [h₄,tiny,mul_le_mul_of_nonneg_left h₁ he.le]

def factor (u : ℚ) (M : ℕ) := (1+u/M)^M

private lemma factor_bounds {u : ℚ} (hu : 0 < u) (hu' : (u:ℝ) ≤ 1/2)
    {M : ℕ} (hM : 0 < M) :
    0 < factor u M ∧ log (factor u M) ≤ u ∧ (u:ℝ)/2 ≤ log (factor u M) ∧
    (u:ℝ) - 1/(4*M) ≤ log (factor u M) := by
  have hu₀ : (0:ℝ) < u := Rat.cast_pos.mpr hu
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm₀ := one_pos.trans_le hm
  let t : ℝ := 1+u/M
  have ht : 0 < t := by unfold t; positivity
  have prod : log (factor u M) = M * log t := by
    unfold factor t
    push_cast
    exact log_pow _ _
  have pos : 0 < factor u M := by unfold factor; positivity
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) hm₀.le
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht) hm₀.le
  have id : (M:ℝ) * (1-t⁻¹) = (M:ℝ)*u/(M+u) := by unfold t; field_simp; ring
  rw [id] at b
  rw [prod]
  refine ⟨pos,a.trans ?_,le_trans ?_ b,le_trans ?_ b⟩
  · unfold t
    field_simp
    linarith
  · field_simp
    nlinarith
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show (u:ℝ)^2 ≤ 1/4 by nlinarith) hm₀.le]

def innerPair (y : ℚ) (k : ℕ) (u : ℚ) (M : ℕ) : ℚ × ℚ :=
  let p := bracket y k (min (u/4) (1/(2*M)))
  (p.2 / factor u M, p.1 * factor u M)

theorem innerPair_spec {z : ℝ} {y : ℚ} {k : ℕ} (hy : exp z ^ k = y)
    (hk : 0 < k) {u : ℚ} (hu : 0 < u) (hu' : (u:ℝ) ≤ 1/2) {M : ℕ} (hM : 0 < M) :
    let p := innerPair y k u M
    exp (z-u) ≤ p.1 ∧ (p.1:ℝ) < p.2 ∧ (p.2:ℝ) ≤ exp (z+u) ∧
      2*(u:ℝ) ≤ log p.2 - log p.1 + 1/M := by
  let η : ℚ := min (u/4) (1/(2*M))
  let p := bracket y k η
  let a := factor u M
  have he : 0 < η := by unfold η; positivity
  have he₁ : (η:ℝ) ≤ u/4 := by unfold η; push_cast; exact min_le_left ..
  have he₂ : (η:ℝ) ≤ 1/(2*M) := by unfold η; push_cast; exact min_le_right ..
  obtain ⟨ha,hi,hm,hg⟩ := factor_bounds hu hu' hM
  change 0 < a at ha
  change log a ≤ (u:ℝ) at hi
  change (u:ℝ)/2 ≤ log a at hm
  change (u:ℝ) - 1/(4*M) ≤ log a at hg
  obtain ⟨hl,lo,up,ratio⟩ := bracket_bounds (exp_pos z) hy hk he
  change 0 < p.1 at hl
  change (p.1:ℝ) ≤ exp z at lo
  change exp z ≤ (p.2:ℝ) at up
  change p.2 ≤ (1+η)*p.1 at ratio
  have hx : (0:ℝ) < p.1 := Rat.cast_pos.mpr hl
  have hy' := (exp_pos z).trans_le up
  have ha' : (0:ℝ) < a := Rat.cast_pos.mpr ha
  have hu₀ : (0:ℝ) < u := Rat.cast_pos.mpr hu
  have he₀ : (0:ℝ) < η := Rat.cast_pos.mpr he
  have hratio : log p.2 ≤ (η:ℝ) + log p.1 := by
    have hr := log_le_log hy' (Rat.cast_le.mpr ratio)
    rw [Rat.cast_mul,Rat.cast_add,Rat.cast_one,log_mul (by positivity) hx.ne'] at hr
    linarith only [hr,log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+η)]
  have l := log_le_log hx lo
  have h := log_le_log (exp_pos z) up
  rw [log_exp] at l h
  change exp (z-u) ≤ ((p.2 / a:ℚ):ℝ) ∧ ((p.2/a:ℚ):ℝ) < ((p.1*a:ℚ):ℝ) ∧
    ((p.1*a:ℚ):ℝ) ≤ exp (z+u) ∧
    2*(u:ℝ) ≤ log ((p.1*a:ℚ):ℝ) - log ((p.2/a:ℚ):ℝ) + 1/M
  rw [Rat.cast_div,Rat.cast_mul,← log_le_log_iff (exp_pos _) (div_pos hy' ha'),
      ← log_lt_log_iff (div_pos hy' ha') (mul_pos hx ha'),
      ← log_le_log_iff (mul_pos hx ha') (exp_pos _), log_exp,log_div hy'.ne' ha'.ne',
      log_mul hx.ne' ha'.ne',log_exp]
  have ep : (1:ℝ)/M = 1/(2*M) + 2*(1/(4*M)) := by ring
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
