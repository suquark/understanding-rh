import RH.Primes.Tests.BinaryEndGrid
import RH.Primes.Rounding.CodeSeparate
import RH.Primes.Rounding.Sampling
import RH.Primes.Rounding.Proof

/-! Exact half-open dyadic cells. Their logarithmic widths are small enough
to separate even consecutive integers up to U. -/
noncomputable section
open Finset Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private Disk.primeWeight from RH.Analysis.PrimeCounts.PrimeBound
open private OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.weight_bound from RH.Primes.Rounding.Proof
namespace Disk.Binary.Mix

abbrev Shifts (t : ℕ) := ↥(Finset.Ico (-(t:ℤ)) t)

def left (J t : ℕ) (i : Fin (C J t)) (j : Shifts t) :=
  log (z J t i.val) + (j.val:ℝ)*log 2

def right (J t : ℕ) (i : Fin (C J t)) (j : Shifts t) :=
  log (z J t (i.val+1)) + (j.val:ℝ)*log 2

def M (J t : ℕ) := (b t:ℝ)^3 / (X J t:ℝ)

theorem log_b (t : ℕ) : log (b t) = t * log 2 := by
  simp [b,log_pow]

theorem one_z (J t i : ℕ) : 1 ≤ z J t i :=
  le_add_of_nonneg_right (by positivity)

theorem last_z (J t : ℕ) : z J t (C J t) = 2 := by
  have hc : 0 < (C J t:ℝ) := by exact_mod_cast C_pos J t
  rw [z, div_self hc.ne']; norm_num

theorem width (J t : ℕ) (i : Fin (C J t)) (j : Shifts t) :
    right J t i j - left J t i j ≤ 1/(C J t:ℝ) := by
  have p := z_pos J t i.val
  have r := z_pos J t (i.val+1)
  unfold left right
  rw [add_sub_add_right_eq_sub, ← log_div r.ne' p.ne']
  refine (log_le_sub_one_of_pos (div_pos r p)).trans ?_
  rw [div_sub_one p.ne']
  have d : z J t (i.val+1)-z J t i.val = 1/(C J t:ℝ) := by
    unfold z; push_cast; ring
  rw [d]
  exact div_le_self (by positivity) (one_z ..)

theorem cover {t : ℕ} (J : ℕ) {y : ℝ}
    (hy : -log (b t) < y ∧ y ≤ log (b t)) :
    ∃ i : Fin (C J t), ∃ j : Shifts t, left J t i j < y ∧ y ≤ right J t i j := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨i,j,lo,hi⟩ := cell_cover J t y
  obtain ⟨l,r⟩ := log_z_bounds J t i
  rw [log_b] at hy
  have jmem : j ∈ Finset.Ico (-(t:ℤ)) t := by
    rw [mem_Ico]
    constructor
    · by_contra! h
      have e : (j:ℝ)+1 ≤ -(t:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith only [hi,r,hy.1,mul_le_mul_of_nonneg_right e hl.le]
    · by_contra! h
      have e : (t:ℝ) ≤ j := by exact_mod_cast h
      linarith only [lo,l,hy.2,mul_le_mul_of_nonneg_right e hl.le]
  exact ⟨i,⟨j,jmem⟩,lo,hi⟩

theorem mem_primes (J t : ℕ) (p : Nat.Primes) :
    p ∈ primes J t ↔ p.val ≤ U J t :=
  Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

theorem card_bound (J t : ℕ) : (primes J t).card ≤ U J t := by
  have h : (primes J t).card ≤ (Finset.Icc 1 (U J t)).card :=
    card_le_card_of_injOn (fun p : Nat.Primes => p.val)
      (fun p hp => mem_Icc.mpr ⟨p.property.pos,(mem_primes J t p).mp hp⟩)
      Nat.Primes.coe_nat_injective.injOn
  simpa using h

lemma mass_nonneg_prime (p : Nat.Primes) : 0 ≤ dLog p := (Disk.primeWeight p).1

theorem dLog_bound {J t : ℕ} (hlog : log (U J t) ≤ b t)
    {p : Nat.Primes} (hp : p ∈ primes J t) {u : ℝ} (hu : u ≤ log (b t))
    (hx : -log (b t) < log p.val - T J t + u) :
    dLog p ≤ M J t := by
  have b0 : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
  have x0 : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  have p0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have ub : (p.val:ℝ) ≤ U J t := by exact_mod_cast (mem_primes J t p).mp hp
  rw [U,Nat.cast_mul,Nat.cast_pow] at ub hlog
  refine (Disk.primeWeight p).2.1.trans
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.weight_bound b0 x0 hlog ⟨?_,ub⟩)
  rw [← log_le_log_iff (by positivity) p0, log_div x0.ne' (by positivity),log_pow,X_cast]
  unfold T at hx
  push_cast
  linarith

/-- A cell with its left endpoint removed has at most one prime in it. -/
theorem bounded {J t : ℕ} (hb : 1 < b t) (hlog : log (U J t) ≤ b t)
    {u : ℝ} (hu : u ≤ log (b t)) (i : Fin (C J t)) (j : Shifts t) :
    cell J t i j.val u ∈ Set.Icc 0 (M J t) := by
  unfold cell
  constructor
  · exact sum_nonneg fun p _ => by split <;> [exact mass_nonneg_prime p; exact le_rfl]
  refine Round.sum_ite_le_unique (by unfold M; positivity) (fun p hp lower =>
    dLog_bound hlog hp hu ?_) ?_
  · have h0 := log_nonneg (one_z J t i.val)
    have e : -(t:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast (mem_Ico.mp j.property).1
    rw [log_b]
    linarith only [h0,lower.1,mul_le_mul_of_nonneg_right e
      (log_pos (by norm_num : (1:ℝ)<2)).le]
  · rintro p hp ⟨hp₁,hp₂⟩ p' hp' ⟨hq₁,hq₂⟩
    by_contra hne
    have hu₀ : 0 < (U J t:ℝ) := by exact_mod_cast U_pos J t
    have hCU : (U J t:ℝ) ≤ C J t := by
      exact_mod_cast Nat.mul_le_mul_left (X J t) (Nat.pow_le_pow_right (by omega : 0 < b t)
        (by decide : 2 ≤ 4))
    have gap := (one_div_le_one_div_of_le hu₀ hCU).trans
      (Round.log_separation p.property.pos p'.property.pos
        (by exact_mod_cast (mem_primes J t p).mp hp : (p.val:ℝ) ≤ U J t)
        (by exact_mod_cast (mem_primes J t p').mp hp')
        (fun e => hne (Nat.Primes.coe_nat_injective e)))
    have wid := width J t i j
    unfold left right at wid
    apply gap.not_gt
    rw [abs_lt]
    constructor <;> linarith only [hp₁,hp₂,hq₁,hq₂,wid]

end Disk.Binary.Mix
