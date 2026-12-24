import RH.Digits.Comparison.BinaryFanPaidPads
import RH.Digits.Comparison.BinaryInitial
import RH.Digits.Comparison.BinaryFanCopies
import RH.Digits.Fans.BinaryFanWidth

/-! A fan of words is priced by grouping the free choices by rank.
Transposing them restores the actual enumeration by lane.
The second word is computed only after the first fan has been recorded.
Both lists are then available for the extra horizontal copies. -/
universe u
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical

namespace UniformDigits.BinaryFanPaid
open BinaryCompute BinaryInitial
open BinaryView (appendFan origin given before splitBoth Missing missingWord)

variable {Ω : Type u} {G : Filter Ω} {K : Type} [Field K]
    {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}
    {v : Params} {n : ℕ}

private def transpose (L : Type) (v : Params) (n : ℕ) :
    (L × Front v n) ≃ (L × (Face v → Word n)) :=
  ⟨fun i => (i.1,fun a l => i.2 l a), fun i => (i.1,fun l a => i.2 a l),
    fun _ => rfl,fun _ => rfl⟩

private theorem collect (i : Rank v) (x : Word n) (y : Front v n) :
    Fin.cases (x - ∑ a : Face v, (fun l => y l a : Word n)) (fun a l => y l a) i =
      fun l => leaves (x l) (y l) i := by
  refine Fin.cases ?_ (fun _ => rfl) i
  funext l
  change (x - ∑ a : Face v, (fun l => y l a : Word n)) l = x l - ∑ a, y l a
  rw [Pi.sub_apply,Finset.sum_apply]

private theorem transpose_part {L : Type} (V : View Plane L) (x : L → Word n)
    (v : Params) :
    (V.comap Prod.fst ⊔ fanView (m:=bins v.B+1)
      (BinaryChoice.points v (given v)) x).comap (transpose L v n) = appendFan v n V x := by
  ext p i j
  simp only [View.rel_sup,View.rel_comap,fanView,View.rel_join,View.rel_copies,
    appendFan,transpose,Equiv.coe_fn_mk,collect]

private def fanError (v : Params) (n : ℕ) := (n:ℝ)/(2*(v.B:ℝ)^5000)

theorem one_fan (rows : Direct.Table (G.map p))
    {L : Type} [Finite L] [Nonempty L] {V : View Plane L}
    {b : L → Word n} {f e : ℝ} (paid : Paid p J V V b 0 f e)
    (held : V.center.HoldsOn (Cell.hull (given v)) id) (x : L → Word n) :
    Paid p J (appendFan v n V x) (appendFan v n V x)
      (b ∘ Prod.fst) 0 f (e+fanError v n) := by
  have step := paid.fan (m:=bins v.B+1) rows (given v) (BinaryChoice.points v (given v))
    x (held.map x) (BinaryChoice.old_sites v _) (BinaryChoice.mask_cost v _)
  have re := step.reindex rows (transpose L v n)
  rw [transpose_part] at re
  refine re.mono_err (add_le_add le_rfl ?_)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,Nat.cast_pow,Real.log_pow]
  push_cast
  calc
    _ ≤ (1/((v.m:ℝ)*(v.B:ℝ)^5000)) * n := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg n) UniformPrice.c_bounds.2.le) (by positivity)
    _ = n/((v.m:ℝ)*(v.B:ℝ)^5000) := by ring
    _ ≤ fanError v n := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by
      have h := Nat.cast_pos (α:=ℝ) |>.mpr (B_pos v); positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast v.q_two.trans v.q_le_m)
        (pow_nonneg (Nat.cast_nonneg _) _))

/-- Charge the sum of the actual increments for the two fans. -/
theorem add_missing_exact (rows : Direct.Table (G.map p)) {e f : ℝ}
    (split : Paid p J (splitBoth v n) (splitBoth v n) (fun i => BinaryInitial.word n i.1)
      0 f e) :
    Paid p J (before v n) (before v n) (fun i => BinaryInitial.word n i.1)
      0 f (e + 2 * n * Real.log 2 * (1/(v.B:ℝ)^200 + 1/((v.B:ℝ)^121)^2)) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Nat.card (Word n) by
    exact_mod_cast Nat.card_pos (α:=Word n))
  have copies := split.copy_sum rows axis (missingWord v n)
    (fun i => BinaryChoice.cell v (given v) i.2.val) (BinaryView.missing_held v n)
  refine copies.mono_err (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (BinaryChoice.omitted_two v (given v)) hl).trans_eq ?_
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,Nat.cast_pow,Real.log_pow]
  push_cast
  ring

theorem two (rows : Direct.Table (G.map p))
    (start : Paid p J (origin v n) (origin v n) (BinaryInitial.word n) 0 (floor v n) 0) :
    Paid p J (before v n) (before v n)
      (fun i => BinaryInitial.word n i.1) 0 (floor v n) (wordErr v n) := by
  have init := BinaryView.core_hold v n
  have neg := one_fan rows start init BinaryCompute.first
  have pos := one_fan rows neg (BinaryView.retain v n BinaryCompute.first init) (second v n)
  apply add_missing_exact rows
  rw [show (n:ℝ)/(v.B:ℝ)^5000 = 0 + fanError v n + fanError v n by rw [fanError]; ring]
  exact pos.reindex rows (BinaryView.ordered v n)

end UniformDigits.BinaryFanPaid
