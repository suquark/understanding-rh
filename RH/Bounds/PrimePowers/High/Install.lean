module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.High.Batch
public import RH.Bounds.PrimePowers.Readout.Cover

/-!
# Installing a schedule

Given output signals and a shape template (assigning a tent to each batch),
extend a sensor family by the sensors from the schedule. For each block
we append one new sensor per batch per signal.

This file also contains cost-normalization arithmetic: a bound for the cost of
adding a block, expressed using the block length and ratio of scale bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

variable {n : ℕ} {R L : Type}
variable (shape : Batch → Tent) (z : Fin n → L → R)

/-- The new sensors for a block. -/
def fresh (block : Block) : Sensors R L where
  I := Fin block.length × Fin n
  tent i := shape (block.get i.1)
  z i := z i.2

/-- All sensors present after the given installation history.
Includes the initial family. -/
def install (S : Sensors R L) : Hist → Sensors R L
  | [] => S
  | block :: hist => install S hist ++ fresh shape z block

variable {S : Sensors R L}

/-- Any initial sensor remains installed. -/
lemma install_has_old (hist : Hist) {w : L → R} {t : Tent} (h : S.Has w t) :
    (install shape z S hist).Has w t := by
  induction hist with
  | nil => exact h
  | cons _ _ ih => exact ih.inl _

/-- Every batch gives an installed sensor for every output. -/
lemma install_has (S : Sensors R L) (j : Fin n) {b : Batch} {hist : Hist}
    (hb : b ∈ hist.flatten) :
    (install shape z S hist).Has (z j) (shape b) := by
  induction hist with
  | nil => simp at hb
  | cons block hist ih =>
    rw [install]
    rw [List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      exact Sensors.Has.inr _ ⟨(i, j), rfl, rfl⟩
    · exact (ih hb).inl _

variable {block : Block} {lo hi : ℝ}

/-- One summand for each center. This keeps the factor gain/2 and all
the individual scales, before taking a uniform estimate over a block. -/
lemma priced_centers (r : Radius) {before after U gain : ℝ}
    (hn : 0 < n)
    (h : gain / 2 * (after - before) ≤ hi * (U + 4 * exp (-gain / 2) *
      ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r)) :
    gain / 2 * (after / n - before / n) ≤
      hi * (U/n + 4 * exp (-gain / 2) *
        ∑ i : Fin block.length, 1 / (block.get i).left r) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r) =
      n * ∑ i : Fin block.length, 1 / (block.get i).left r := by
    change (∑ i : Fin block.length × Fin n, 1 / (block.get i.1).left r) = _
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change (∑ _ : Fin n, 1 / (block.get i).left r) = (n:ℝ) * (1 / (block.get i).left r)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [he] at h
  rw [← sub_div, ← mul_div_assoc, div_le_iff₀ hn']
  apply h.trans_eq
  field_simp

lemma priced_block (r : Radius) {before after U gain : ℝ} (hU : 0 ≤ U)
    (hg : 2 ≤ gain) (hn : 0 < n) (hlo : 0 < lo) (hhi : 0 < hi)
    (hb : ∀ b ∈ block, lo ≤ b.scale)
    (h : gain / 2 * (after - before) ≤ hi * (U + 4 * exp (-gain / 2) *
      ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r)) :
    after / n ≤ before / n + hi * (U / n) +
      8 * exp (-gain / 2) * block.length * (hi / lo) := by
  have he := priced_centers shape z r hn h
  have hi' : ∑ i : Fin block.length, 1 / (block.get i).left r ≤ block.length * (2 / lo) := by
    calc
      _ ≤ ∑ _i : Fin block.length, 2 / lo := by
        apply Finset.sum_le_sum
        intro i _
        apply (div_le_div_iff₀ (Batch.left_pos ..) hlo).mpr
        have mem : block.get i ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
        linarith [(block.get i).half_scale_le_left r, hb _ mem]
      _ = _ := by simp
  rw [add_assoc, ← sub_le_iff_le_add']
  have hg' : 1 ≤ gain / 2 := by linarith
  apply ((le_div_iff₀' (zero_lt_one.trans_le hg')).mpr he).trans
  have hsum : 0 ≤ ∑ i : Fin block.length, 1 / (block.get i).left r :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Batch.left_pos ..).le
  refine (div_le_self (mul_nonneg hhi.le (add_nonneg
    (div_nonneg hU (Nat.cast_nonneg n)) (mul_nonneg (by positivity) hsum))) hg').trans ?_
  calc
    _ ≤ hi * (U / n + 4 * exp (-gain / 2) * (block.length * (2 / lo))) := by gcongr
    _ = _ := by ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
