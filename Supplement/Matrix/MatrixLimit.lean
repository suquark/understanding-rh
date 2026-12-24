module
public import Supplement.Matrix.MatrixCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! A sufficient finite power for every requested accuracy. Only an
integer bound on the exponents and a fee budget enter the schedule. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Real Finset Function
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable [Fintype I] [Nonempty I]

def fee (a b : Plane) : ℝ := (r.width (pair a b) + dist a b) * log 2 + 1

theorem error_fee (a b : Plane) {m : ℕ} (hm : 0 < m) :
    dist a b * log m ≤ (Nat.clog 2 m : ℝ) * fee r a b ∧
    Ground.tax r.width (pair a b) m ≤ (Nat.clog 2 m : ℝ) * fee r a b := by
  have nn := r.laws.nn (pair a b) (by simp [pair])
  have dn : 0 ≤ dist a b := dist_nonneg
  have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
  have logle : log m ≤ (Nat.clog 2 m : ℝ) * log 2 := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m)
  constructor
  · refine (mul_le_mul_of_nonneg_left logle dn).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by unfold fee; rw [add_mul]; linarith [mul_nonneg nn ln])
      (Nat.cast_nonneg _)
  unfold Ground.tax fee
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [add_mul]
  linarith [mul_nonneg dn ln]

theorem approx_of_length (a b : Plane) (s : I → K) (e : I → ℕ)
    (hs : ∀ i, s i ≠ 0) {c : ℝ} (rate : ∀ i, log (v (s i)) = -(c * (e i:ℝ)))
    (cal : r.Calibrated) (hd : 0 < dist a b)
    {ε : ℝ} (he : 0 < ε) {R k N : ℕ} (hR : ∀ i, e i ≤ R)
    (hk : 2 * fee r a b ≤ k * (ε/2)) (hN : powerCap R k ≤ N) :
    ∀ᶠ u in G, |r.real (Layout.wire a b I) (diag s) u - formula e c (dist a b)| < ε := by
  let m := (groups (total e N)).card
  obtain ⟨hn,hsize⟩ := powerCap_bound hN
  have hp : 0 < m := card_pos.mpr (univ_nonempty.image _)
  have cnt : m^k ≤ 2^N := (Nat.pow_le_pow_left (num_groups e N hR) k).trans hsize
  have tax := Family.binary_tax cnt (half_pos he) hk
  obtain ⟨lo,hi⟩ := error_fee r a b hp
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by positivity
  filter_upwards [power_bound r a b s e hs rate cal hd N (half_pos (half_pos he))] with u test
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ np.le
    linarith only [test.1,lo.trans tax,mul_le_mul_of_nonneg_right n he.le,he]
  · apply lt_of_mul_lt_mul_left _ np.le
    linarith only [test.2,hi.trans tax,mul_le_mul_of_nonneg_right n he.le,he]

theorem approx (a b : Plane) (s : I → K) (e : I → ℕ)
    (hs : ∀ i, s i ≠ 0) {c : ℝ} (rate : ∀ i, log (v (s i)) = -(c * (e i:ℝ)))
    (cal : r.Calibrated) (hd : 0 < dist a b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in G, |r.real (Layout.wire a b I) (diag s) u - formula e c (dist a b)| < ε := by
  let R := Finset.univ.sup e
  let k := ⌈2 * fee r a b / (ε/2)⌉₊
  exact approx_of_length r a b s e hs rate cal hd he (R:=R)
    (fun i => le_sup (f:=e) (mem_univ i))
    ((div_le_iff₀ (half_pos he)).mp (Nat.le_ceil _)) (le_refl (powerCap R k))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
