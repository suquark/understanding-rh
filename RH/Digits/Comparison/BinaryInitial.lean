-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Splitting.BinaryInitialStage

/-! The original word and permutation have the same price in both fields.
A one-sided estimate for the rational price suffices. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open PriceDescent.Window Filter Topology Real Certified Certified.Watch
open scoped Classical

namespace UniformDigits.BinaryInitial
open UniformPrice (c)

variable {Ω : Type*} {G : Filter Ω} {k I : Type} [Field k]
    {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)} {n B : ℕ}
    [Finite I] {V W : View Plane I} {b : I → Fin n → ZMod 2}
    {z e f : ℝ}

theorem Paid.mirror (paid : Paid p J V W b z
    (n * (c - 3*c/(2*(B:ℝ)^120))) e)
    (hB : 16 ≤ B) (bound : e ≤ 5*n/(B:ℝ)^200) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
      Direct.valueAt (p u) V + z + n * (c - 3*c/(B:ℝ)^120) ≤
        J.center (W ⊔ View.copy !₂[0,1] b) u + ε := by
  intro ε he
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc := UniformPrice.c_bounds.1
  have hbig : 16 ≤ (B:ℝ)^80 := by
    have hl : 16 ≤ (B:ℝ) := by exact_mod_cast hB
    exact hl.trans (le_self_pow₀ (by linarith) (by decide))
  have aux : (5:ℝ)/(B:ℝ)^200 ≤ 3*c/(2*(B:ℝ)^120) := by
    field_simp
    linarith only [mul_le_mul hc.le hbig (by norm_num) (by linarith)]
  have small := mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg n)
  filter_upwards [paid ε he] with u h
  have hi := h
  unfold tip at hi
  rw [show (n:ℝ)*(5/(B:ℝ)^200) = 5*n/(B:ℝ)^200 by ring] at small
  rw [show 3*c/(B:ℝ)^120 = 2*(3*c/(2*(B:ℝ)^120)) by ring]
  linarith only [hi,small,bound]

theorem base_paid {H : ℝ} (rows : Direct.Table (G.map p))
    (vertical : ∀ᶠ u in G, f ≤ J.center (start n H ⊔ View.copy tip (word n)) u -
      J.center (start n H) u) :
    Paid p J (start n H) (start n H) (word n) 0 f 0 := by
  intro ε he
  let Y := View.copies (wordSites H) (id : (Fin n → ZMod 2) → Fin n → ZMod 2)
  let P := View.copies (controller H)
    (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
  filter_upwards [vertical, eventually_map.mp (Direct.prod rows.toReading Y P),
    eventually_map.mp (Direct.copies_width rows (Fin n → ZMod 2) (wordSites H) (half_pos he)),
    eventually_map.mp (Direct.copies_width rows (Equiv.Perm (Fin n)) (controller H) (half_pos he)),
    J.center_prod Y P, J.center_copies_width (Fin n → ZMod 2) (wordSites H),
    J.center_copies_width (Equiv.Perm (Fin n)) (controller H)] with u hl hp hy hπ e w v
  have ey := (abs_le.mp hy).2
  have ep := (abs_le.mp hπ).2
  rw [← w] at ey
  rw [← v] at ep
  change Direct.valueAt (p u) Y - J.center Y u ≤ _ at ey
  change Direct.valueAt (p u) P - J.center P u ≤ _ at ep
  rw [show start n H = Y.prod P by rfl, hp]
  rw [show start n H = Y.prod P by rfl, e] at hl
  linarith only [hl,ey,ep]

end UniformDigits.BinaryInitial
