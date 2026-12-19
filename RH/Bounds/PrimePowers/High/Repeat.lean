module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.High.Batch

/-!
# Scheduling a stage by adding batches one at a time

Near zero (i.e. as the log center tends to minus infinity), we will be able to add
a single batch cheaply, conditional on the batches installed thus far. Here we just
record the combinatorics of repeating such a step:
* hit specified log centers modulo any period one at a time;
* retain separation, so this stage itself can serve as a source of gain;
* by hitting the classes of a regular grid we cover the dilation classes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter

variable {r : Radius}

/-- A family of centers with controlled mutual separation and upper bound.
We always have room for one more on the left, in the logarithmic coordinate. -/
structure Pool (r : Radius) (cap : ℝ) (stage : Stage) (hist : Hist) (centers : Finset ℝ) :
    Prop where
  apart : (centers : Set ℝ).Pairwise (fun z y => 2 * r.inner ≤ |z - y|)
  bound : ∀ z ∈ centers, z + r.inner ≤ cap
  used : ∀ z ∈ centers, Batch.mk stage z ∈ hist.flatten

variable {cap : ℝ} {stage : Stage} {hist : Hist} {centers : Finset ℝ}

/-- The integer K bounds inverse left endpoints on every installed window. -/
def Fits (r : Radius) (hist : Hist) (K : ℕ) : Prop :=
  ∀ t ∈ hist.flatten, 1 ≤ K * t.left r

lemma Fits.mono {K M : ℕ} (fit : Fits r hist K) (le : K ≤ M) : Fits r hist M :=
  fun t h => (fit t h).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (t.left_pos r).le)

lemma Pool.enlarge (hp : Pool r cap stage hist centers) {K : ℕ}
    (fit : Fits r hist K) (hcap : 1 ≤ (K:ℝ) * exp cap)
    {z : ℝ} (hz' : K * exp z ≤ 1/2) : z ∉ centers ∧
      Pool r cap stage ([⟨stage, z⟩] :: hist) (insert z centers) := by
  have hK : 0 < (K:ℝ) := pos_of_mul_pos_left (one_pos.trans_le hcap) (exp_pos _).le
  have le (y : ℝ) (hy : 1 ≤ K * exp y) : z ≤ y - 2*r.inner := by
    have h : 2 * exp z ≤ exp y := by
      apply (mul_le_mul_iff_right₀ hK).mp
      linarith only [hz',hy]
    have htwo : 2*r.inner ≤ log 2 := by
      linarith [r.inner_small,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    refine le_trans ?_ (sub_le_sub_left htwo y)
    rw [le_sub_iff_add_le, ← exp_le_exp, exp_add, exp_log (by norm_num), mul_comm]
    exact h
  have hzcap := le cap hcap
  have hz (y) (hy : y ∈ centers) : z ≤ y - 2*r.inner :=
    le y ((fit _ (hp.used y hy)).trans
      (mul_le_mul_of_nonneg_left (Batch.left_lt_scale ..).le hK.le))
  constructor
  · intro h
    linarith [hz z h, r.inner_pos]
  constructor
  · rw [Finset.coe_insert]
    intro x hx y hy hne
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · contradiction
      · exact le_abs.mpr (Or.inr (by linarith [hz y hy]))
    · rcases hy with rfl | hy
      · exact le_abs.mpr (Or.inl (by linarith [hz x hx]))
      · exact hp.apart hx hy hne
  · simpa only [Finset.forall_mem_insert] using And.intro (show z + r.inner ≤ cap by linarith [r.inner_pos])
      hp.bound
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp only [List.flatten_cons, List.mem_append]
      exact Or.inr (hp.used x hx)

/-- The only prescribed phases are the n midpoints of one log period.
Cycle through the same list when a larger intermediate pool is wanted. -/
def phase (n : ℕ) (period : ℝ) (i : ℕ) : ℝ :=
  let mesh := period / n
  ((i % n : ℕ) : ℝ) * mesh + mesh / 2

lemma phase_le {t : ℝ} (n : ℕ) (hp : 0 < t) (i : ℕ) :
    0 ≤ phase n t i ∧ phase n t i ≤ t := by
  by_cases hn : 0 < n
  swap
  · simp [phase, Nat.eq_zero_of_not_pos hn, hp.le]
  have h : ((i % n:ℕ):ℝ)+1 ≤ n := by exact_mod_cast Nat.mod_lt i hn
  have hm : 0 < t/n := by positivity
  have ha := mul_le_mul_of_nonneg_right h hm.le
  rw [mul_div_cancel₀ _ (by positivity)] at ha
  change 0 ≤ ((i%n:ℕ):ℝ) * (t/n) + (t/n)/2 ∧ _
  exact ⟨by positivity, by change ((i%n:ℕ):ℝ) * (t/n) + (t/n)/2 ≤ t; linarith only [hm,ha]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
