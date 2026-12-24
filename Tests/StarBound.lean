import RH.Prices.Fractions.ScaleSubset

/-! An explicit bound for the common label on all points of S.
Adjoin the origin, use every segment from the origin to S once, then
forget the added copy. The estimate is uniform even if S contains 0. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window
open ShortFit Filter Real
open Certified.Kit.LocalSheet.Dynamic
open scoped Classical
namespace InsertRows.Uniform.Regular
variable {K : Type} [Field K] {G : Filter (Row K)} (h : Regular G)
include h

theorem explicit_bit (s : Finset Plane) :
    ∀ᶠ w in G, w (Intrinsic.common K s (Fin 2)) ≤ ∑ x ∈ s, size x := by
  let E := insert (0:Plane) s
  let f : E → Plane := Subtype.val
  let a : E := ⟨0,Finset.mem_insert_self ..⟩
  have comp : (Obj.map f (coin K E)).Res (Intrinsic.common K s (Fin 2)) := by
    rw [coin,← Raw.map_obj,Raw.map_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,Finset.mem_insert_of_mem x.prop⟩,rfl⟩
  have eq : (∑ i : E, size (f i - f a)) = ∑ x ∈ s, size x := by
    change (∑ i : E, size (i.val - 0)) = _
    simp only [sub_zero,Finset.sum_coe_sort E size]
    by_cases mem : (0 : Plane) ∈ s
    · simp [E,mem]
    · simp [E,mem,size]
  filter_upwards [h.laws.res comp,h.star f a] with w l star
  exact l.trans (star.trans_eq eq)

theorem explicit_shared (s : Finset Plane) (A : Type) [Finite A] [Nonempty A]
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, log 2 * w (Intrinsic.common K s A) ≤
      (∑ x ∈ s, size x) * log (Nat.card A) + δ := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [h.explicit_bit s,label_close h.laws h.bounded (Subtype.val : s → Plane) A
    (div_pos hd pos)] with w bound he
  have close := (le_div_iff₀' pos).mp (abs_le.mp he).2
  have eq : log 2 * (w (Intrinsic.common K s (Fin 2)) * bits A) =
      w (Intrinsic.common K s (Fin 2)) * log (Nat.card A) := by
    rw [bits,logb,mul_left_comm,mul_div_cancel₀ _ pos.ne']
  rw [mul_sub,eq] at close
  have nn := log_nonneg (show (1:ℝ) ≤ Nat.card A by exact_mod_cast Nat.card_pos (α:=A))
  exact (sub_le_iff_le_add'.mp close).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right bound nn) _)

#print axioms explicit_bit
#print axioms explicit_shared
end InsertRows.Uniform.Regular
