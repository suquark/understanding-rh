module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.Normed.Module.Basic

/-! Choose the length of a finite sequence of price tests. Half the tolerance
pays for the tests themselves. The other half pays for the mean increase
in the squared displacement of the intercepts. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

/-- A sufficient lower threshold for the number of steps. Its upper
endpoint can be supplied as a rational number. -/
def need (P G τ M D r ε : ℝ) :=
  let A := P*M/τ
  let K := D/r^2 * (G^2 * (M-1))
  max (A*G/r) (P*A*K/(ε/2))

def steps (h : ℚ) := ⌈h⌉₊ + 1

def stride (P M τ : ℝ) (h : ℚ) := (P*M/τ)/(steps h)

theorem stride_pos {P M τ : ℝ} (hp : 0 < P) (hm : 0 < M) (ht : 0 < τ)
    (h : ℚ) : 0 < stride P M τ h := by unfold stride steps; positivity

/-- One step stays inside the allowed margin. The fees for all the steps
fit the requested bound, including their quadratic correction. -/
theorem step_budget {P G τ M U D r eps : ℝ} {q : ℚ}
    (hp : 0 < P) (hm : 0 < M) (hg : 0 < G) (hτ : 0 < τ) (hr : 0 < r)
    (heps : 0 < eps) (large : need P G τ M D r eps ≤ q) :
    let t := stride P M τ q
    t*G ≤ r ∧ (steps q:ℝ)*t*(U + eps/2/P + t*(D/r^2)*(G^2*(M-1)))/M ≤ (P*U+eps)/τ := by
  let L := D/r^2
  let A := P*M/τ
  let K := L * (G^2 * (M-1))
  have hA : 0 < A := by unfold A; positivity
  let ε := eps/2
  have hε : 0 < ε := half_pos heps
  let T := max (A*G/r) (P*A*K/ε)
  let N := steps q
  have hN : max (A*G/r) (P*A*K/ε) < (N:ℝ) := by
    change T < (N:ℝ)
    have up : (q:ℝ) ≤ ⌈q⌉₊ := by exact_mod_cast Nat.le_ceil q
    unfold N steps
    rw [Nat.cast_add,Nat.cast_one]
    exact large.trans_lt (up.trans_lt (lt_add_one _))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  have hn : (0:ℝ) < N := (div_pos (mul_pos hA hg) hr).trans h₁
  have room : A/N * G ≤ r := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm r]
    exact ((div_lt_iff₀ hr).mp h₁).le
  refine ⟨room, ?_⟩
  apply (le_div_iff₀' hτ).mpr
  change τ*((N:ℝ)*(A/N)*(U+ε/P+A/N*L*(G^2*(M-1)))/M) ≤ _
  have total : τ*((N:ℝ)*(A/N)/M) = P := by unfold A; field_simp
  rw [mul_div_right_comm, ←mul_assoc, total]
  calc
    _ = P*U + ε + P*A*K/N := by
      unfold K
      rw [mul_add P, mul_add P, mul_div_cancel₀ ε hp.ne']
      ring
    _ ≤ P*U + ε + ε := by
      apply add_le_add le_rfl
      rw [div_le_iff₀ hn,mul_comm ε]
      exact ((div_lt_iff₀ hε).mp h₂).le
    _ = _ := by unfold ε; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
