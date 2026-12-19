import RH.Primes.Intervals.A40Inner

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
open Finset Real Tally

abbrev Bag := Finset Nat.Primes

/-- Round each primary prime only after multiplying its weight by m.
Twice the bit length leaves half of log 2 for the window error. -/
def steps (S T : Bag) :=
  2*(Nat.log 2 (radical S*radical T)+1)

def receipt (S : Bag) (n : ℕ) := (amount S n : ℚ)

def Accept (q m : ℕ) (R : ℚ) (S T : Bag) : Prop :=
  let n := steps S T
  ((q:ℚ)^m * R)^n ≤ (2:ℚ)^n * (receipt S (m*n) * receipt T n)

instance (q m : ℕ) (R : ℚ) (S T : Bag) : Decidable (Accept q m R S T) :=
  by unfold Accept; dsimp only; infer_instance

private lemma rec_pos (S : Bag) (n : ℕ) : 0 < receipt S n :=
  Nat.cast_pos.mpr (amount_pos S n)

private lemma combined (S T : Bag) (m : ℕ) :
    let n := steps S T
    let v := log (receipt S (m*n)) + log (receipt T n)
    let A := m * (∑ p ∈ S, dLog p) + ∑ p ∈ T, dLog p
    v ≤ n*A ∧ n*A ≤ v + n*log 2/2 := by
  intro n v A
  obtain ⟨l,h⟩ := accumulated S (m*n)
  obtain ⟨l',h'⟩ := accumulated T n
  have hr : log (radical S) + log (radical T) ≤ n*log 2/2 := by
    have hs := rad_pos S
    have ht := rad_pos T
    have hl := bits _ (Nat.mul_pos hs ht)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl
    unfold n steps
    push_cast
    linarith only [hl]
  rw [Nat.cast_mul] at l h
  unfold v A receipt
  simp only [Rat.cast_natCast]
  constructor
  · linarith only [l,l']
  · linarith only [h,h',hr]

theorem balanced {q m : ℕ} {R : ℚ} (hq : 0 < q) (hr : 0 < R)
    (S T : Bag) :
    let H := m * log q + log R
    let A := m * (∑ p ∈ S, dLog p) + ∑ p ∈ T, dLog p
    (H - 1/4 ≤ A → Accept q m R S T) ∧
    (Accept q m R S T → H - 3/4 ≤ A) := by
  intro H A
  let n := steps S T
  have hn : 0 < n := by unfold n steps; positivity
  have hs := rec_pos S (m*n)
  have ht := rec_pos T n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : Accept q m R S T ↔ n*H ≤ n*log 2 + (log (receipt S (m*n)) + log (receipt T n)) := by
    change ((q:ℚ)^m * R)^n ≤ (2:ℚ)^n * (receipt S (m*n) * receipt T n) ↔ _
    rw [← Rat.cast_le (K:=ℝ), ← log_le_log_iff (by positivity) (by positivity)]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, log_pow, log_mul (by positivity : (q:ℝ)^m ≠ 0) (by positivity : (R:ℝ) ≠ 0)]
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    simp only [log_pow]
    rfl
  have low : 1/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have high : log 2 ≤ 3/4 := by
    apply (log_le_log (by norm_num) (show (2:ℝ) ≤ (9/8)^6 by norm_num)).trans
    rw [log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/8)]
  obtain ⟨l,h⟩ := combined S T m
  change _ ≤ (n:ℝ)*A at l
  change (n:ℝ)*A ≤ _ at h
  rw [eq]
  constructor
  · intro he
    linarith only [h,mul_le_mul_of_nonneg_left he hn'.le,mul_le_mul_of_nonneg_left low hn'.le,hn']
  intro he
  apply le_of_mul_le_mul_left _ hn'
  linarith only [l,he,mul_le_mul_of_nonneg_left high hn'.le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
