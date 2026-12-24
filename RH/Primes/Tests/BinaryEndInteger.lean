-- Modified for the v2 source cleanup. See NOTICE.
import RH.Primes.Tests.BinaryEndLength
import Mathlib.Data.Nat.Log

/-! Two exact integer comparisons. A logarithmic length is tested with
the bit length of a rational product's integer part, without constructing
the integer 2^C₀. Enumerate the 2t choices at each cell only if the
whole interval has length at least the allowance. -/
open Finset Real MeasureTheory Filter
namespace Disk.Binary

theorem failedRatio_pos (J t : ℕ) (e : Fin (C J t) → ℤ) :
    0 < failedRatio J t e := by
  refine prod_pos fun d hd => ?_
  obtain ⟨p,q⟩ := failed_pos hd
  exact div_pos (Rat.cast_pos.mp q) (Rat.cast_pos.mp p)

theorem failedRatio_log (J t : ℕ) (e : Fin (C J t) → ℤ) :
    log (failedRatio J t e) = ∑ d ∈ failed J t e, (log (d.2:ℝ) - log (d.1:ℝ)) := by
  rw [failedRatio,Rat.cast_prod,log_prod]
  · refine sum_congr rfl fun d hd => ?_
    obtain ⟨p,q⟩ := failed_pos hd
    rw [Rat.cast_div,log_div q.ne' p.ne']
  · intro d hd
    obtain ⟨p,q⟩ := failed_pos hd
    rw [Rat.cast_div]
    exact (div_pos q p).ne'

def belowPow (c : ℕ) (r : ℚ) : Bool :=
  let k := ⌊r⌋₊
  decide (k = 0 ∨ Nat.log2 k < c)

theorem belowPow_ok (c : ℕ) (r : ℚ) : belowPow c r = true ↔ r < (2:ℚ)^c := by
  have hc : (2:ℕ)^c ≠ 0 := (pow_pos (by decide : 0 < 2) c).ne'
  have h : ⌊r⌋₊ < 2^c ↔ r < (2:ℚ)^c := by simpa using Nat.floor_lt' (a:=r) hc
  rw [belowPow,decide_eq_true_eq,← h,Nat.log2_eq_log_two]
  by_cases hz : ⌊r⌋₊ = 0
  · simp [hz]
  · rw [or_iff_right hz,Nat.log_lt_iff_lt_pow (by decide) hz]

def checkShift (J t : ℕ) (e : Fin (C J t) → ℤ) : Bool :=
  belowPow C₀ (failedRatio J t e)

theorem checkShift_iff (J t : ℕ) (e : Fin (C J t) → ℤ) :
    checkShift J t e = true ↔ volume (bad J t e) < ENNReal.ofReal cap := by
  have hp : 0 < (failedRatio J t e:ℝ) := Rat.cast_pos.mpr (failedRatio_pos ..)
  rw [checkShift,belowPow_ok,bad_length,← failedRatio_log,ENNReal.ofReal_lt_ofReal_iff cap_pos,
    ← Rat.cast_lt (K:=ℝ),Rat.cast_pow,Rat.cast_ofNat,
    ← log_lt_log_iff hp (by positivity),log_pow]
  rfl

def shifts (J t : ℕ) (a : Fin (C J t) → Fin (2*t)) (i : Fin (C J t)) : ℤ :=
  (a i).val - (t:ℤ)

@[noinline] def checkLong (J t : ℕ) : Bool :=
  decide (∀ a : Fin (C J t) → Fin (2*t), checkShift J t (shifts J t a) = true)

def checkScale (J t : ℕ) : Bool :=
  if 2*t < C₀ then true else checkLong J t

theorem shifts_valid (J t : ℕ) (a : Fin (C J t) → Fin (2*t)) (i : Fin (C J t)) :
    -(t:ℤ) ≤ shifts J t a i ∧ shifts J t a i < t := by
  unfold shifts
  have h := (a i).isLt
  omega

theorem shifts_all (J t : ℕ) (e : Fin (C J t) → ℤ)
    (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t) :
    ∃ a, shifts J t a = e := by
  refine ⟨fun i => ⟨(e i+t).toNat,by have := he i; omega⟩,?_⟩
  funext i
  have := he i
  simp only [shifts]
  omega

theorem short_window {J t : ℕ} (short : 2*t < C₀) (e : Fin (C J t) → ℤ) :
    volume (bad J t e) < ENNReal.ofReal cap := by
  have subset : bad J t e ⊆ Set.Icc (-log (b t)) (log (b t)) := fun _ h => h.1
  apply lt_of_le_of_lt (measure_mono subset)
  rw [Real.volume_Icc, ENNReal.ofReal_lt_ofReal_iff cap_pos]
  have h : (2:ℝ)*t < C₀ := by exact_mod_cast short
  rw [cap,b,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  linarith only [mul_lt_mul_of_pos_right h (log_pos (by norm_num : (1:ℝ)<2))]

theorem checkScale_iff (J t : ℕ) :
    checkScale J t = true ↔ ∀ e : Fin (C J t) → ℤ,
      (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) → volume (bad J t e) < ENNReal.ofReal cap := by
  rw [checkScale]
  split
  · exact ⟨fun _ e _ => short_window (by assumption) e,fun _ => rfl⟩
  rw [checkLong,decide_eq_true_eq]
  constructor
  · intro pass e he
    obtain ⟨a,rfl⟩ := shifts_all J t e he
    exact (checkShift_iff ..).mp (pass a)
  · exact fun pass a => (checkShift_iff ..).mpr (pass _ (shifts_valid J t a))

theorem checkScale_sound {J t : ℕ} (_hJ : 100000 ≤ J) (ok : checkScale J t = true) :
    ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      volume (bad J t e) < ENNReal.ofReal cap :=
  (checkScale_iff J t).mp ok

def IntegerCriterion : Prop :=
  ∀ J : ℕ, 100000 ≤ J → ∀ᶠ t : ℕ in atTop, checkScale J t = true

end Disk.Binary
