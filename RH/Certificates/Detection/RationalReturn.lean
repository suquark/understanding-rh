-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Detection.RationalAnswers
import Mathlib.Tactic.Linarith

/-! A local price is attached to a rational job. The extension moves no
site in that job. Only the global column needs to be read at a new site. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]

variable (m : ℕ)
open Algebraic

def rounded (y : Readings K) : Readings K
  | .inl a => Amount.zero.larger (y (H (Obj.map (site m) a)))
  | .inr b => y (.inr b)

theorem row_at (y : Readings K) :
    read (rounded m y) ∘ H = (response y).H ∘ Obj.map (site m) := by
  funext a
  change (Amount.zero.larger (y (H (Obj.map (site m) a)))).val =
    max 0 (y (H (Obj.map (site m) a))).val / Real.log 2 * Real.log 2
  rw [Amount.val_larger,Amount.val_zero,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

omit [NumberField K] in
lemma same_loss {t : LocalTest (Obj K Plane)} (ht : hits t) :
    ∀ᶠ m : ℕ in atTop, ∀ (p : ℕ) (f g : Page K),
      t.loss p (f ∘ Obj.map (site m)) g = t.loss p f g := by
  have held (x : Obj K Plane) := same (grid_map snap fixed_snap x)
  rw [←show t.map (Obj.map snap) = t from ht]
  cases t with
  | bounds x _ =>
    filter_upwards [held x] with m h
    intro p f g
    simp only [LocalTest.map,LocalTest.loss,Function.comp_apply,h]
  | _ => exact .of_forall fun _ _ _ _ => rfl

theorem preserve (b : Unified.Bundle K) :
    ∀ᶠ m : ℕ in atTop, ∀ (y : Readings K) {δ : ℝ}, 0 ≤ δ →
      Asked b.1 b.2.1 b.2.2 0 (response y).H ((response y).P b.1) →
      Asked b.1 b.2.1 b.2.2 δ (read (rounded m y) ∘ H)
        (fun v => read (rounded m y) ∘ P b.1 v) := by
  have edge := eventually_all.mpr fun e : ↥b.2.2 =>
    same (K:=K) (s_wire e.val.prop.1 e.val.prop.2)
  have tests := eventually_all.mpr fun i : ↥b.2.1 => same_loss i.val.grid
  filter_upwards [same (placed (K:=K) b.1.val.2.1),edge,tests] with m target wire loss
  intro y δ hd ok
  rw [row_at]
  have l : (fun v => read (rounded m y) ∘ P b.1 v) = (response y).P b.1 := rfl
  rw [l]
  refine ⟨?_,?_,?_⟩
  · unfold recorded
    simp only [Task.hat,Function.comp_apply,Task.target,target]
    exact (neg_le_neg hd).trans ok.1
  · intro i hi
    have e := wire ⟨i,hi⟩
    unfold recorded
    simp only [Task.hat,Function.comp_apply,e]
    exact (neg_le_neg hd).trans (ok.2.1 i hi)
  · intro i hi
    change i.t.loss _ (b.1.hat (response y).H ∘ Obj.map (site m)) _ ≤ _
    rw [loss ⟨i,hi⟩]
    exact (ok.2.2 i hi).trans hd

variable (w : ℚ ≃+* K) {Z : Kit K}
theorem all_at (r : Batch Z) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∀ y, fits w (prefixAt n) y →
    ((pages r).protect globalKey).holds δ (read (rounded k y)) := by
  have geo := eventually_all.mpr fun t : ↥r.1 => (reader w).all_rules t.val.prop hd
  have books := eventually_all.mpr fun b : ↥r.2 => preserve b.val
  filter_upwards [geo,books] with k hk keep
  have stages : ∀ᶠ u in answers w, ∀ t ∈ r.1,
      t.val.holds δ (u.H ∘ Obj.map (site k)) := by
    filter_upwards [eventually_all.mpr hk] with u hu t ht
    exact hu ⟨t,ht⟩
  filter_upwards [(above w).mp stages,(above w).mp (scanned w r.2)] with n h₁ h₂ y hy
  apply Test.allow _ _ hd.le
  · rintro (a|b) ok
    · change 0 ≤ (Amount.zero.larger _).val
      rw [Amount.val_larger,Amount.val_zero]
      exact le_max_left ..
    · cases ok
  rw [pages_ok]
  constructor
  · rw [row_at]
    exact h₁ y hy
  · exact fun b hb => keep ⟨b,hb⟩ y hd.le (h₂ y hy b hb)

end ExactPrice.RationalOnly
end
