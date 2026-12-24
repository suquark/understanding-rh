module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Geometric
import all RH.Coefficients.Sectors.Geometric

/-! A single finite list of sectors for all lengths in a bounded interval. -/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
open Real

@[expose] noncomputable def wireValue (r b : ℝ) : ℝ := r * log (1 / (1 - exp (b / r)))

@[expose] noncomputable def wireRate (r b : ℝ) (n d : ℕ) : ℝ :=
  (r * log (Nat.card (Word n d)) + b * d) / n

private theorem lower_den {a B r : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : r ≤ B) :
    a / (a+B) ≤ 1 - exp (-a/r) := by
  have hB := hr.trans_le hu
  have hq : exp (-a/r) ≤ B / (a+B) := by
    rw [neg_div, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    have h := mul_le_mul_of_nonneg_right ((add_one_le_exp (a/B)).trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_left ha.le hr hu))) hB.le
    rw [add_mul, div_mul_cancel₀ _ hB.ne', one_mul] at h
    rw [one_mul, mul_comm B]
    exact h
  have hplus : a / (a+B) + B / (a+B) = 1 := by
    rw [← add_div, div_self (by positivity : a+B ≠ 0)]
  linarith

theorem wireValue_mul (r b : ℝ) {t : ℝ} (ht : 0 < t) :
    wireValue (t*r) (t*b) = t * wireValue r b := by
  simp only [wireValue, mul_div_mul_left _ _ ht.ne', mul_assoc]

theorem wireValue_le {r B b : ℝ} (hr : 0 ≤ r) (hu : r ≤ B) (hb : b < 0) :
    wireValue r b ≤ B^2 / (-b) := by
  let a := -b
  have ha : 0 < a := neg_pos.mpr hb
  rcases hr.eq_or_lt with rfl | hr
  · simpa [wireValue] using (by positivity : 0 ≤ B^2 / a)
  have hB := hr.trans_le hu
  have hd : a / (a+B) ≤ 1 - exp (b/r) := by
    simpa [a] using lower_den ha hr hu
  have hp : 0 < 1 - exp (b/r) := lt_of_lt_of_le (by positivity) hd
  have hl : log (1 / (1 - exp (b/r))) ≤ B/a := calc
    _ ≤ 1 / (1 - exp (b/r)) - 1 := log_le_sub_one_of_pos (by positivity)
    _ ≤ 1 / (a / (a+B)) - 1 := sub_le_sub (one_div_le_one_div_of_le (by positivity) hd) le_rfl
    _ = B/a := by field_simp; ring
  calc
    _ ≤ r * (B/a) := mul_le_mul_of_nonneg_left hl hr.le
    _ ≤ B * (B/a) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = B^2 / (-b) := by rw [← mul_div_assoc, sq]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

theorem occupied (K : ℕ) : (range (K+1)).Nonempty :=
  ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩

def bestRate (d a : ℝ) (N K : ℕ) :=
  (range (K+1)).sup' (occupied K) (Word.wireRate d (-a) N)

theorem log_mass {d a : ℝ} (hd : 0 < d) (ha : 0 < a) {N : ℕ} (hn : 0 < N) (k : ℕ) :
    0 < mass (exp (-a/d)) N k ∧
    d * log (mass (exp (-a/d)) N k) =
      (Word.wireRate d (-a) N k - Word.wireValue d (-a)) * N := by
  have hm := Word.card_pos hn k
  have hy := sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hd))
  unfold mass Word.wireRate Word.wireValue
  refine ⟨by positivity,?_⟩
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow,log_exp,one_div,log_inv]
  field_simp
  ring

theorem rate_upper {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) {N : ℕ} (hn : 0 < N) (k : ℕ) :
    Word.wireRate d (-a) N k ≤ Word.wireValue d (-a) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp only [Word.wireRate,Word.wireValue,zero_mul,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity)) (by positivity)
  have hz := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hd)
  obtain ⟨hp,e⟩ := log_mass hd ha hn k
  have h := mul_nonpos_of_nonneg_of_nonpos hd.le
    (Real.log_nonpos hp.le (individual hn k (exp_pos _) hz))
  rw [e] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h (by positivity))

theorem wire_fixed {d B a : ℝ} (hd : 0 ≤ d) (hb : d ≤ B) (ha : 0 < a)
    {N K : ℕ} (hn : 0 < N) (cut : (N:ℝ)*B ≤ K*a) :
    0 ≤ Word.wireValue d (-a) - bestRate d a N K ∧
    Word.wireValue d (-a) - bestRate d a N K ≤ B * log (2*(K:ℝ)+1) / N := by
  refine ⟨sub_nonneg.mpr (sup'_le _ _ fun k _ => rate_upper hd ha hn k), ?_⟩
  have hB := hd.trans hb
  have hlog : 0 ≤ log (2*(K:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) K])
  have np : 0 < (N:ℝ) := by positivity
  rcases hd.eq_or_lt with rfl | hd
  · have u : 0 ≤ bestRate 0 a N K := le_trans
      (show 0 ≤ Word.wireRate 0 (-a) N 0 by simp [Word.wireRate])
      (le_sup' _ (mem_range.mpr (Nat.zero_lt_succ K)))
    simp only [Word.wireValue,zero_mul]
    exact (sub_nonpos.mpr u).trans (by positivity)
  let z := exp (-a/d)
  have hp : 0 < z := exp_pos _
  have hz : z < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hd)
  have hc : (N:ℝ)*z ≤ K*(1-z) := by
    have u := (div_le_iff₀ (show 0 < a+B by positivity)).mp (Word.lower_den ha hd hb)
    apply (mul_le_mul_iff_left₀ ha).mp
    linarith only [mul_le_mul_of_nonneg_right cut (sub_nonneg.mpr hz.le),
      mul_le_mul_of_nonneg_left u np.le]
  obtain ⟨k,hk,h⟩ := sandwich hn hp hz hc
  obtain ⟨m,e⟩ := log_mass hd ha hn k
  have u := mul_nonneg hd.le (log_nonneg h)
  rw [log_mul (by positivity) m.ne',mul_add,e] at u
  rw [le_div_iff₀ np]
  have v := mul_le_mul_of_nonneg_right (show Word.wireRate d (-a) N k ≤ bestRate d a N K
    from le_sup' _ hk) np.le
  linarith only [u,v,mul_le_mul_of_nonneg_right hb hlog]

end OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
end

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

/-- The binary digit count of the coefficient 2K+1. -/
def bits (K : ℕ) : ℕ := Nat.log 2 (2*K+1) + 1

theorem log_le_bits (K : ℕ) : log (2*(K:ℝ)+1) ≤ bits K := by
  have h : 2*(K:ℝ)+1 < 2^bits K := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*K+1)
  have u := log_le_log (by positivity) h.le
  rw [log_pow] at u
  refine u.trans (mul_le_of_le_one_right (by positivity) ?_)
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

def table (N K : ℕ) := (range (K+1)).image fun k => (N,k)

theorem table_pos {N K : ℕ} (hn : 0 < N) {j : ℕ × ℕ} (h : j ∈ table N K) : 0 < j.1 := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact hn

/-- L bounds B/a and M bounds 6B/ε. With s bits for 2L+M+1, doubling
2s times suffices. The actual test uses the number of bits of 2K+1. -/
def limit (L M : ℕ) := Nat.log 2 (2*L+M+1) + 1

theorem enough {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) {L M K : ℕ} (hm : 6*B ≤ M*ε)
    (hk : K ≤ 2^(limit L M + limit L M)*L) :
    2*B*bits K < ((2^(limit L M + limit L M):ℕ):ℝ)*ε := by
  let s := limit L M
  have h : 2*L+M+1 < 2^s := Nat.lt_pow_succ_log_self (by decide) _
  have hc : (bits K:ℝ) ≤ ((s+s+s:ℕ):ℝ) := by
    norm_cast
    apply Nat.log_lt_of_lt_pow (by omega : 2*K+1 ≠ 0)
    rw [pow_add 2 (s+s)]
    have u := Nat.mul_lt_mul_of_pos_left (show 2*L+1 < 2^s by omega)
      (show 0 < 2^(s+s) by positivity)
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (2^(s+s)) 2,Nat.mul_assoc] at u
    have np : 0 < 2^(s+s) := by positivity
    change K ≤ 2^(s+s)*L at hk
    omega
  have hs : (s:ℝ) < ↑(2^s:ℕ) := by exact_mod_cast Nat.lt_two_pow_self
  have u : (M:ℝ) < ↑(2^s:ℕ) := by exact_mod_cast (show M < 2^s by omega)
  calc
    2*B*bits K ≤ 2*B*((s+s+s:ℕ):ℝ) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (6*B)*s := by push_cast; ring
    _ ≤ (M*ε)*s := mul_le_mul_of_nonneg_right hm (by positivity)
    _ < ((2^s:ℕ):ℝ)*ε*((2^s:ℕ):ℝ) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (mul_le_mul_of_nonneg_right u.le he.le) hs (by positivity) (by positivity)
    _ = _ := by change _ = ((2^(s+s):ℕ):ℝ)*ε; rw [pow_add,Nat.cast_mul]; ring

theorem at_length {B a ε : ℝ} (ha : 0 < a) {N K : ℕ} (hn : 0 < N)
    (cut : (N:ℝ)*B ≤ K*a) (test : 2*B*bits K < N*ε) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ B) :
    ∃ j ∈ table N K, Word.wireValue r (-a) - ε/2 < Word.wireRate r (-a) j.1 j.2 ∧
      Word.wireRate r (-a) j.1 j.2 ≤ Word.wireValue r (-a) := by
  obtain ⟨k,hk,h⟩ := exists_mem_eq_sup' (occupied K) (Word.wireRate r (-a) N)
  have hi := (wire_fixed hr hu ha hn cut).2
  unfold bestRate at hi
  rw [h] at hi
  refine ⟨(N,k),mem_image_of_mem _ hk,sub_lt_comm.mp (hi.trans_lt ?_),rate_upper hr ha hn k⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith only [test,mul_le_mul_of_nonneg_left (log_le_bits K) (hr.trans hu)]

theorem menu {B b ε : ℝ} (hB : 0 < B) (hb : b < 0) (he : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), (∀ j ∈ S, 0 < j.1) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ B →
        ∃ j ∈ S, Word.wireValue r b - ε / 2 < Word.wireRate r b j.1 j.2 := by
  have ha := neg_pos.mpr hb
  let s := limit ⌈B/(-b)⌉₊ ⌈6*B/ε⌉₊
  let N := 2^(s+s)
  let K := ⌈(N:ℝ)*B/(-b)⌉₊
  have hn : 0 < N := by unfold N; positivity
  have hk : K ≤ N*⌈B/(-b)⌉₊ := by
    unfold K
    rw [Nat.ceil_le,Nat.cast_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have test := enough hB.le he ((div_le_iff₀ he).mp (Nat.le_ceil (6*B/ε))) hk
  refine ⟨table N K,fun _ h => table_pos hn h,fun r hr hu => ?_⟩
  obtain ⟨j,hj,lo,_⟩ := at_length ha hn
    ((div_le_iff₀ ha).mp (Nat.le_ceil (N*B/(-b)))) test hr hu
  exact ⟨j,hj,by simpa using lo⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
end

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
theorem wire_rate_le {r b : ℝ} (hr : 0 ≤ r) (hb : b < 0) {n : ℕ} (hn : 0 < n) (d : ℕ) :
    wireRate r b n d ≤ wireValue r b := by
  simpa using WeightedCount.rate_upper hr (neg_pos.mpr hb) hn d

theorem wire_menu {B b ε : ℝ} (hB : 0 < B) (hb : b < 0) (he : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), (∀ j ∈ S, 0 < j.1) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ B →
        ∃ j ∈ S, wireValue r b - ε / 2 < wireRate r b j.1 j.2 :=
  WeightedCount.menu hB hb he

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
end
