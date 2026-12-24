import RH.Primes.Tests.BinaryEndBase
import RH.Analysis.Poles.BinaryPeaksPhase
import RH.Analysis.Translations.SignalBound
import RH.Analysis.Poles.PrimePoleBound

/-! The permitted length is independent of all poles. A fixed prefix of
the block suffices once the argument of the pole is known. -/
noncomputable section
open Filter Real Set
namespace Disk
open private signal_decay signal_arithmetic signal_error from RH.Analysis.Translations.SignalBound
namespace Binary

def blockSize (t : ℕ) := Nat.sqrt (t / C₀)

theorem blockSize_large (N : ℕ) : ∀ᶠ t : ℕ in atTop, N ≤ blockSize t :=
  (eventually_ge_atTop (N*N*C₀)).mono fun _ h =>
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < C₀)).mpr h)

theorem blockSize_room (t : ℕ) : blockSize t * blockSize t * C₀ ≤ t :=
  (Nat.le_div_iff_mul_le (by decide : 0 < C₀)).mp (Nat.sqrt_le _)

def BlockAt (J : ℕ) (α κ : ℝ) (t : ℕ) : Prop :=
  ∃ s : ℚ, 0 < s ∧ log (s:ℝ) ∈ Icc (blockSize t*cap) (2*(blockSize t*cap)) ∧
    ∀ j : Fin (blockSize t),
      primeSum α (log 2) (log s) (⌊α*T J t⌋₊+j.val) - log 2 ≤ 2 * exp (-κ*T J t)

/-- Compare a positive cosine term and an arithmetic upper bound.
Only a fixed number of extra degrees is used in this comparison. -/
theorem pole_bound_samples {J : ℕ} {α κ R : ℝ} {a : ℂ}
    (_h4 : 4 ≤ α) (pole : PrimePoles.Pair α a R)
    (pick : ∀ C θ B d : ℝ, 0 < d → ∃ N : ℕ, ∃ᶠ t : ℕ in atTop,
      ∃ u : ℝ, ∃ j : Fin N, let k := ⌊α*T J t⌋₊ + j.val
        0 ≤ u ∧ B ≤ u ∧ C*u ≤ d*T J t ∧ √2/2 ≤ cos (α*a.im*u + θ - k*a.arg) ∧
        primeSum α (log 2) u k - log 2 ≤ 2*exp (-κ*T J t)) :
    κ ≤ α*log ‖a‖ := by
  obtain ⟨L,M,C,θ,B,hL,hM,main⟩ := PrimePoles.translated_bound (c:=log 2) pole (log_pos (by norm_num))
  have hp := pole.positive
  have hr := pole.outer
  have hR := pole.gap
  have ha := pole.right
  let r := ‖a‖
  change κ ≤ α * log r
  by_contra! strict
  have d₁ : 0 < κ-α*log r := sub_pos.mpr strict
  have d₂ : 0 < α*(log R-log r)/2 :=
    half_pos (mul_pos hp (sub_pos.mpr (log_lt_log (zero_lt_one.trans hr) hR)))
  obtain ⟨N,peaks⟩ := pick C θ B _ d₂
  have vanish := (signal_decay (T_tendsto J) d₁ (N*log r) 2).add
    (signal_decay (T_tendsto J) d₂ (log R-log r) M)
  have impossible : L ≤ 0+0 := by
    apply ge_of_tendsto_of_frequently vanish
    apply peaks.mp
    filter_upwards [(T_tendsto J).eventually_ge_atTop 0] with t ht avail
    obtain ⟨u,j,pos,late,fit,aligned,small⟩ := avail
    let k := ⌊α*T J t⌋₊ + j.val
    have kl : α*T J t < (k:ℝ)+1 := by
      unfold k
      push_cast
      linarith [Nat.lt_floor_add_one (α*T J t)]
    have ku : (k:ℝ) ≤ α*T J t + N := by
      unfold k
      rw [Nat.cast_add]
      exact add_le_add (Nat.floor_le (mul_nonneg hp.le ht)) (Nat.cast_le.mpr j.isLt.le)
    have rp : 0 < r^k := pow_pos (zero_lt_one.trans hr) _
    have large := one_le_exp (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ha.le)) pos)
    calc
      L ≤ L * exp (α*(a.re-1)*u) := le_mul_of_one_le_right hL.le large
      _ = L * exp (α*(a.re-1)*u) / r^k * r^k := (div_mul_cancel₀ _ rp.ne').symm
      _ ≤ (2*exp (-κ*T J t) + M * exp (C*u)/R^k) * r^k :=
        mul_le_mul_of_nonneg_right ((main u pos late k aligned).trans (add_le_add_left small _)) rp.le
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (signal_arithmetic hr κ ku) (signal_error hr hR hM kl fit)
  exact hL.not_ge (by simpa using impossible)

theorem pole_bound_block {J : ℕ} {α κ R : ℝ} {a : ℂ}
    (bound : ∃ᶠ t : ℕ in atTop, BlockAt J α κ t)
    (h4 : 4 ≤ α) (pole : PrimePoles.Pair α a R) : κ ≤ α * log ‖a‖ := by
  apply pole_bound_samples (J:=J) h4 pole
  intro C θ B d hd
  obtain ⟨N,turn⟩ := degree_turn pole.upper pole.right
  obtain ⟨K,big⟩ := exists_nat_gt (2*|C|/d)
  obtain ⟨D,late⟩ := exists_nat_gt (B/cap)
  refine ⟨N,bound.mp ?_⟩
  filter_upwards [blockSize_large N,blockSize_large K,blockSize_large D,b_tendsto.eventually_gt_atTop 1]
    with t hN hK hD hb block
  obtain ⟨s,_,hs,good⟩ := block
  let u := log (s:ℝ)
  obtain ⟨j,high⟩ := turn (α*a.im*u+θ-⌊α*T J t⌋₊*a.arg)
  have pos : 0 ≤ u := (mul_nonneg (Nat.cast_nonneg _) cap_pos.le).trans hs.1
  have delayed : B ≤ u := ((div_le_iff₀ cap_pos).mp
    (late.le.trans (Nat.cast_le.mpr hD))).trans hs.1
  refine ⟨u,j,pos,delayed,?_,?_,good ⟨j.val,j.isLt.trans_le hN⟩⟩
  · have size : 2*|C| ≤ blockSize t*d :=
      (div_le_iff₀ hd).mp (big.le.trans (Nat.cast_le.mpr hK))
    have room : (blockSize t:ℝ)*blockSize t*cap ≤ T J t := by
      have h : (blockSize t:ℝ)*blockSize t*C₀ ≤ t := by exact_mod_cast blockSize_room t
      rw [cap,T,m,primeLog J hb,b,Nat.cast_pow,Nat.cast_ofNat,log_pow,← mul_assoc]
      have hp : 0 ≤ log 2 := log_nonneg (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right h hp,
        mul_nonneg (show 0 ≤ 2*(J:ℝ)+99 by positivity) (show 0 ≤ (t:ℝ)*log 2 by positivity)]
    calc
      C*u ≤ |C| * (2*(blockSize t*cap)) :=
        mul_le_mul (le_abs_self _) hs.2 pos (abs_nonneg _)
      _ = 2*|C| * (blockSize t*cap) := by ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right size
          (mul_nonneg (Nat.cast_nonneg (blockSize t)) cap_pos.le),mul_le_mul_of_nonneg_left room hd.le]
  · rw [Nat.cast_add,add_mul,←sub_sub]
    exact high

end Binary
end Disk
