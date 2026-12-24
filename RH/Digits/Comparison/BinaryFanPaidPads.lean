import RH.Digits.Comparison.BinaryFanPaidInput
import RH.Digits.Comparison.BinaryInitialFan
import RH.Digits.Splitting.BinaryMaskCost

/-! Both tables retain the independent total at the negative site.
Splitting there makes that record redundant. Only the enlarged table
retains the total at the positive endpoint. -/
universe u
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical

namespace UniformDigits.BinaryFanPaid
open BinaryCompute BinaryInitial
open BinaryView (Before before leftSite rightSite)

variable {Ω : Type u} {G : Filter Ω} {K : Type} [Field K]
    {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}
    {v : Params} {n : ℕ}

/-- Both segments have the same negative endpoint. -/
private theorem extra_width (v : Params) :
    (Cell.hull {leftSite v, rightSite v}).width - (Cell.hull {leftSite v}).width =
      32*(v.m:ℝ) + (v.m:ℝ)^10 := by
  have h : (2:ℝ) ≤ v.m := by exact_mod_cast v.q_two.trans v.q_le_m
  have a : 32*(v.m:ℝ) ≤ (v.m:ℝ)^10 := by
    rw [show (10:ℕ) = 9+1 by decide, pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (32:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num) h 9)) (by positivity)
  rw [Cell.width_hull,Flat.Cap.width_triangle,perim3,dist_zero_left,dist_zero_right,
    dist_eq_norm,Cell.hull_singleton,Cell.width_seg,leftSite,rightSite,← sub_smul]
  simp only [norm_smul,norm_axis,mul_one,Real.norm_eq_abs]
  rw [abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonpos (by linarith only [a,h]),
    abs_of_nonneg (by positivity)]
  ring

/-- All mask packets are recorded at the left endpoint. Their sum recovers
the old total there, including the packet with rank zero. -/
private theorem split_labels (v : Params) (n : ℕ) (T : Finset Plane) :
    (((before v n).prod (View.copies (insert (leftSite v) T)
      (id : Masks v n → Masks v n))).comap Prod.fst ⊔
      fanView (m:=bins v.B+1) (BinaryChoice.points v {leftSite v}) Prod.snd).comap
      (Equiv.prodAssoc (Before v n) (Masks v n) (Face v → Masks v n)).symm =
      BinaryView.seed v n ⊔ View.copies T (fun z => z.2.1) := by
  apply View.ext
  intro p i j
  constructor
  · exact fun h => ⟨⟨h.1.1,h.2⟩,fun e => h.1.2 (Finset.mem_insert_of_mem e)⟩
  · rintro ⟨⟨old,labels⟩,more⟩
    refine ⟨⟨old,?_⟩,labels⟩
    intro hp
    rcases Finset.mem_insert.mp hp with rfl|e
    · change i.2.1 = j.2.1
      rw [← Seed.mask_sum i,← Seed.mask_sum j]
      exact Finset.sum_congr rfl fun k _ =>
        labels k (BinaryChoice.old_sites v _ k (Finset.mem_singleton_self _))
    · exact more e

private theorem log_masks (v : Params) (n : ℕ) :
    Real.log (Nat.card (Masks v n)) = n * (v.e * Real.log 2) := by
  simp only [Masks, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

private theorem estimate {x m a z : ℝ} (h : x ≤ m) (hx : 0 ≤ x)
    (hm : 0 < m) (ha : 0 ≤ a) (hz : 0 < z) :
    1/(m*z) * (a * (x * Real.log 2)) ≤ 2*a/z := by
  have t : x * Real.log 2 ≤ m :=
    (mul_le_of_le_one_right hx UniformPrice.c_bounds.2.le).trans h
  calc
    _ ≤ 1/(m*z) * (a * m) := by gcongr
    _ ≤ 1/(m*z) * (2 * (a * m)) := mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg ha hm.le]) (by positivity)
    _ = 2*a/z := by field_simp

theorem pads (rows : Direct.Table (G.map p)) {f : ℝ}
    (paid : Paid p J (before v n) (before v n) (fun i => BinaryInitial.word n i.1)
      0 f (wordErr v n)) :
    Paid p J (BinaryView.seed v n) (plus v n) (fun i => i.b) (budget v n) f (err v n) := by
  have len : (32*(v.m:ℝ) + (v.m:ℝ)^10) * Real.log (Nat.card (Masks v n)) = budget v n := by
    rw [log_masks, budget]
    ring
  have price := paid.pad rows (Masks v n) {leftSite v} {leftSite v, rightSite v}
  rw [extra_width,zero_add,len] at price
  have held (T : Finset Plane) (ht : leftSite v ∈ T) :
      ((before v n).prod (View.copies T (id : Masks v n → Masks v n))).center.HoldsOn
        (Cell.hull {leftSite v}) Prod.snd := by
    apply BinaryChoice.copied
    intro p i j h hp
    exact h.2 ((Finset.mem_singleton.mp hp).symm ▸ ht)
  have cut := price.fan (m := bins v.B+1) rows {leftSite v} (BinaryChoice.points v {leftSite v})
    Prod.snd (held _ (Finset.mem_singleton_self _))
    (BinaryChoice.old_sites v _) (BinaryChoice.mask_cost v _)
  have fee : wordErr v n + 1/((v.m:ℝ)*(v.B:ℝ)^5000) * Real.log (Nat.card (Masks v n)) ≤
      err v n := by
    rw [log_masks]
    have em : v.e ≤ v.m := (min_le_left ..).trans v.h_le_m
    refine (add_le_add_right (estimate (Nat.cast_le.mpr em) (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr v.m_pos) (Nat.cast_nonneg n) (pow_pos (Nat.cast_pos.mpr (B_pos v)) _)) _).trans_eq ?_
    unfold wordErr err
    ring
  have q := (cut.mono_err fee).reindex rows
    (Equiv.prodAssoc (Before v n) (Masks v n) (Face v → Masks v n)).symm
  have plain := split_labels v n ∅
  rw [show insert (leftSite v) (∅ : Finset Plane) = {leftSite v} by simp,View.copies_empty,sup_bot_eq] at plain
  rw [plain,split_labels v n {rightSite v},View.copies_singleton] at q
  exact q

end UniformDigits.BinaryFanPaid
