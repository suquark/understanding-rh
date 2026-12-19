module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Primes.Bands.Scale

/-!
Parameters for finite sampling at prime scale `X = m² b^100` and period `B`.

* Sample: relevant primes in `[X/b², X b²]`. Size at most `U = X b²`; log separation
  at least `1/U`; individual weight at most `M = b³/X`.
* Mesh: `n = X b^4` cells, log-trim `δ = 1/m^32`. Width smaller than sample separation,
  so the score in a lifted cell (sum of weights on that cell) is still bounded by `M`.
* Product bound: tilt `2bm`, error `1/(4m)`. We have `n (2bm M)^2 = 4 b^(-88)`,
  so the error contributes `b/2` to the exponent against a negligible second moment cost
  and `O(log m)` log-cardinality of the net.

We collect numerical requirements and check monomial comparisons by logging both sides.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Real Filter

/-- Requirements of the finite sampling argument. -/
public structure Fits (B b m U M n δ : ℝ) : Prop where
  one_lt : 1 < b
  m_pos : 0 < m
  n_pos : 0 < n
  trim_pos : 0 < δ
  -- to ensure the weight bound
  log_bound : log U ≤ b
  -- periods and lifts
  window : 4 * B ≤ log b
  -- width narrower than sample spacing
  width : 2 * (B / n) < 1 / U
  -- Product bound for the common finite grid
  event_bd : m^24 ≤ exp ((2*b*m) * (1 / (2*m) / 2) - n * ((2*b*m) * M) ^ 2)
  -- combined boundary and Lipschitz error
  errors : 2 * log b / B * M + U * (M * (4 * (B / n))) ≤ 1 / (2*m) / 2
  -- bands
  count : n ≤ m ^ 100
  small : 2 * δ < B / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3

local macro "compare_logs" : tactic =>
  `(tactic|
    (first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)])
    <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one]
    <;> push_cast
    <;> linarith)

private theorem fit {B b m U M n δ : ℝ}
    (hB : 0 < B) (hb : 1 < b) (hm : 0 < m) (hU : 0 < U) (hM : 0 < M) (hn : 0 < n) (hδ : 0 < δ)
    (hwindow : 4 * B ≤ log b)
    (hBlo : -log b ≤ log B)
    (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m)
    (hmhi : 1000 * log m ≤ b)
    (hUlog : log U = 2 * log m + 102 * log b)
    (hMlog : log M = -(2 * log m + 97 * log b))
    (hnlog : log n = 2 * log m + 104 * log b)
    (hδlog : log δ = -(32 * log m)) :
    Fits B b m U M n δ := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < log b := log_pos hb
  have hb2 := log_le_self hlog.le
  have hBhi := log_le_self hB.le
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  have h4 := log_le_self (by norm_num : (0 : ℝ) ≤ 4)
  refine {
    one_lt := hb
    m_pos := hm
    n_pos := hn
    trim_pos := hδ
    log_bound := by linarith
    window := hwindow
    width := by compare_logs
    event_bd := ?_
    errors := ?_
    count := by compare_logs
    small := by compare_logs
    buffer := by compare_logs
    loss := by compare_logs
  }
  · have hv : n * ((2*b*m) * M) ^ 2 ≤ 1 := by compare_logs
    rw [show (2*b*m) * (1 / (2*m) / 2) = b / 2 by field_simp]
    apply le_trans _ (exp_le_exp.mpr (show b / 2 - 1 ≤ _ from sub_le_sub_left hv _))
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_exp]
    norm_num
    linarith
  · refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · compare_logs
    · compare_logs

private theorem instantiate {B b m : ℝ} (hB : 0 < B) (hb : 1 < b) (hm : 0 < m)
    (hwindow : 4 * B ≤ log b) (hBlo : -log b ≤ log B) (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m) (hmhi : 1000 * log m ≤ b) :
    let X := m ^ 2 * b ^ 100
    Fits B b m (X * b ^ 2) (b ^ 3 / X) (m ^ 2 * b ^ 104) (1 / m ^ 32) := by
  have hb' : 0 < b := zero_lt_one.trans hb
  dsimp
  refine fit hB hb hm (by positivity) (by positivity) (by positivity) (by positivity)
    hwindow hBlo hlarge hmlo hmhi ?_ ?_ ?_ ?_
  all_goals
    simp (disch := positivity) only [log_pow, log_div, log_mul, log_one]
    push_cast
    ring

/-- A fixed choice D=M=m⁴ suffices at every admissible finite scale. -/
public theorem code_scale {B b m : ℝ} (hB : 0 < B) (hb : 1 < b) (hm : 0 < m)
    (hwindow : 4 * B ≤ log b) (hBlo : -log b ≤ log B) (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m) :
    m ^ 2 * b ^ 100 * b ^ 2 < m ^ 4 ∧
    4 / m ^ 4 ≤ B / (m ^ 2 * b ^ 104) ∧
    6 * (1 / m ^ 32) * (m ^ 4 * exp B * (m ^ 4 * m ^ 4 + 1)) < 1 := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have h4 := log_le_self (by norm_num : (0 : ℝ) ≤ 4)
  have h6 := log_le_self (by norm_num : (0 : ℝ) ≤ 6)
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨by compare_logs, by compare_logs, ?_⟩
  have hu : 1 ≤ m ^ 4 * m ^ 4 := by compare_logs
  have h : m ^ 4 * m ^ 4 + 1 ≤ 2 * (m ^ 4 * m ^ 4) := by linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) ?_
  compare_logs

/-- A lower limit on b sufficient for rounding. The input r is the
integer selecting the permitted dilation bands. -/
@[expose] public def roundCut (q J r : ℕ) : ℕ := max r (max (q^200) ((2000*J)^2))

public theorem fits_at {q J r b : ℕ} (hq : 1 < q) (hJ : 100000 ≤ J)
    (hb : roundCut q J r ≤ b) :
    let m := b ^ J
    let N := m ^ 2 * b ^ 104
    let δ := 1 / (m : ℝ)^32
    let D := m^4
    r ≤ b ∧ q ≤ b ∧
      Fits (log q) b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ ∧
      Xval b m * (b : ℝ)^2 < (D : ℝ) ∧ 0 < D ∧ 0 < D ∧
      4 / (D : ℝ) ≤ log q / (N : ℝ) ∧
      6 * δ * ((D : ℝ) * exp (log q) * ((D : ℝ) * D + 1)) < 1 := by
  obtain ⟨hr,hb⟩ := max_le_iff.mp hb
  obtain ⟨hp,hs⟩ := max_le_iff.mp hb
  have hqb : q ≤ b := (Nat.le_self_pow (by decide) q).trans hp
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have h1 : 1 < (b:ℝ) := by exact_mod_cast (hq.trans_le hqb)
  have h0 := lt_trans zero_lt_one h1
  have hB := log_pos hq'
  have hlo : 1/2 ≤ log q := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hq
    have lh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at lh
    linarith [log_le_log (by norm_num) this]
  have hh : 200 * log q ≤ log b := by
    have h := log_le_log (by positivity : 0 < (q:ℝ)^200) (by exact_mod_cast hp : (q:ℝ)^200 ≤ b)
    rw [log_pow] at h
    exact_mod_cast h
  have large : 100 ≤ log b := by linarith
  have window : 4 * log q ≤ log b := by linarith
  have blo : -log b ≤ log (log q) := by
    have hi : (log q)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hB]; linarith
    linarith [one_sub_inv_le_log_of_pos hB]
  have lo : 1000 * log b ≤ log ((b:ℝ)^J) := by
    rw [log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1000 ≤ J)) (log_pos h1).le
  have hi : 1000 * log ((b:ℝ)^J) ≤ b := by
    have hsq : 2000 * (J:ℝ) ≤ √(b:ℝ) :=
      (le_sqrt (by positivity) h0.le).mpr (by exact_mod_cast hs)
    have hlog : log b ≤ 2 * √(b:ℝ) := by
      have h := log_le_self (sqrt_nonneg (b:ℝ))
      rw [log_sqrt h0.le] at h
      linarith
    rw [log_pow]
    calc
      _ ≤ 1000 * ((J:ℝ) * (2 * √(b:ℝ))) := by gcongr
      _ = 2000 * (J:ℝ) * √(b:ℝ) := by ring
      _ ≤ √(b:ℝ) * √(b:ℝ) := by gcongr
      _ = (b:ℝ) := mul_self_sqrt h0.le
  have code := code_scale hB h1 (by positivity) window blo large lo
  have hb₀ : 0 < b := by omega
  dsimp only
  refine ⟨hr,hqb,?_,?_,by positivity,by positivity,?_⟩
  · unfold Xval
    push_cast
    exact instantiate hB h1 (by positivity) window blo large lo hi
  · unfold Xval
    push_cast
    exact code.1
  · push_cast
    exact code.2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
