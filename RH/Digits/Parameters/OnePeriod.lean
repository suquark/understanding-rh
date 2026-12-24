import RH.Digits.Tables.BinaryComputeTable
import RH.Geometry.Reflection.Lanes.CommEstimate
import RH.Geometry.Reflection.Lanes.CommWireCore
import Mathlib.Data.Nat.Choose.Basic

/-! The first position has the largest B. Its exponent therefore meets
the finite wire bound at every position, for any residue price family. -/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open PriceDescent.Window Filter LocalMirror.IceLane Twist

namespace UniformDigits.OnePeriod
open BinaryInitial BinaryCompute
open UniformPrice (c)

/-- The threshold (2T)^6 for T = B₀^3000. -/
def exponentAt (B : ℕ) : ℕ := (2 * B^3000)^6

/-- One block per symmetric shift matrix, with one lane per binary row. -/
def count (k : ℕ) : ℕ :=
  let d := 2^k
  2 ^ ((d+1)*d/2 + d)

def block (v : Params) : ℕ :=
  count (exponentAt ((v.N-v.m+v.P+1)^40))

theorem block_pos (v : Params) : 0 < block v := by
  unfold block count
  exact pow_pos (by decide) _

variable {Ω : Type*} {G : Filter Ω}

/-- The commutator and the permutation have their upper endpoint at
the same height H = T². There is no change of scale between them. -/
theorem wire_at_height (J : Ice G (ZMod 2)) {T : ℝ} (ht : 3 ≤ T)
    {k : ℕ} (hk : (2*T)^6 ≤ (k:ℝ)) :
    ∀ᶠ u in G, 2*T^2-4/(3*T) <
      perLane J u (count k) (highEdge (controller (T^2)) (T^2)) := by
  let H := T^2
  let M := H-2/(3*T)
  have tp : 0 < T := by linarith only [ht]
  have hp : 0 < H := by unfold H; positivity
  have hl : M ≤ H := sub_le_self _ (by positivity)
  have hn : 0 < count k := by unfold count; positivity
  have hd : 0 < 2^k := Nat.pow_pos (by decide)
  let : NeZero (2^k) := ⟨hd.ne'⟩
  have hdiv : 2^((2^k+1:ℕ).choose 2 + 2^k) ∣ count k := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    exact dvd_refl _
  have r : 27 ≤ T^3 :=
    (show (27:ℝ) ≤ 3^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) ht _)
  have enough : 16*H + 9*H^2/(1/T) < (H-1/T/2-M) * (k:ℝ) := by
    unfold M H
    field_simp
    nlinarith only [hk, pow_pos tp 3,
      mul_nonneg (show 0 ≤ T^3 by positivity) (show 0 ≤ T^3-27 by linarith only [r])]
  have size : bits (Fin (2^k)) = (k : ℝ) := by simp [bits_eq,Real.logb_pow]
  filter_upwards [BinaryExplicit.Comm.direct_price J (Fin (2^k)) hp (show 0 < 1/T by positivity),
    BinaryExplicit.DirectList.symmetric_wire J hp hd hn hdiv hl ⟨k,rfl⟩] with u price win
  rw [show 2*T^2-4/(3*T) = 2*M by unfold M H; ring]
  apply win
  rw [size] at price ⊢
  linarith only [price,enough]

/-- Subtract the cost of returning a word from height H to height 1.
The charge for the permutation is the same on both sides. -/
theorem gain (J : Ice G (ZMod 2)) {T : ℝ} (ht : 3 ≤ T)
    {k : ℕ} (hk : (2*T)^6 ≤ (k:ℝ)) :
    ∀ᶠ u in G,
      let n := count k
      let W := start n (T^2)
      (n:ℝ) * (c - 4*c / (3*T)) ≤
        J.center (W ⊔ View.copy tip (BinaryInitial.word n)) u - J.center W u := by
  let H := T^2
  let n := count k
  have hn : 0 < n := by unfold n count; exact pow_pos (by decide) _
  have tp : 0 < T := by linarith only [ht]
  have hh : 1 ≤ H := one_le_pow₀ (n:=2) (show 1 ≤ T by linarith only [ht])
  have hp := zero_lt_one.trans_le hh
  have bill := wire_at_height J ht hk
  have hs := controlled hp
  have top : H • tip ∈ wordSites H := by simp [wordSites]
  have perm : bits (Equiv.Perm (Fin n)) * c = Real.log n.factorial := by
    rw [bits,Real.logb,UniformPrice.c,div_mul_cancel₀ _ Ice.logTwo.ne']
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  have nc : 0 ≤ n*c := mul_nonneg (Nat.cast_nonneg _) Ice.logTwo.le
  filter_upwards [bill,
    turn J hs hn top hh,cost_to_center J hs hn (K:=wordSites H),
    raw_cost J n H] with u low back centre base
  have budget := low.le.trans back
  have edge : H+1-4/(3*T) ≤ perLane J u n (revealed (wordSites H) (controller H)).obj :=
    by linarith only [budget]
  rw [add_mul,mul_assoc (Flat.width (controller H)) _ c,perm] at centre
  change (n:ℝ) * (c - 4*c/(3*T)) ≤ _ - J.center (start n H) u
  rw [base,word_width hp.le,show c - 4*c/(3*T) = (H+1-4/(3*T)-H)*c by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right edge nc,centre]

theorem block_ok (v : Params) (j : Index v) {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod 2)) :
    ∀ᶠ u in G,
      let d := atPosition v j
      let W := BinaryInitial.start (block v) (controllerHeight d)
      (block v:ℝ) * (c - 3 * c / (2*(d.B:ℝ)^120)) ≤
        J.center (W ⊔ View.copy !₂[0,1] (BinaryInitial.word (block v))) u - J.center W u := by
  let B := (atPosition v j).B
  let T := (firstRadius v:ℝ)^3000
  have key : (B:ℝ) ≤ firstRadius v := Nat.cast_le.mpr (current_le (atPosition v j))
  have hb : (3:ℝ) ≤ B := by
    exact_mod_cast (show 3 ≤ B from le_trans (by decide) (atPosition v j).precision_min)
  have ho : (1:ℝ) ≤ B := by linarith only [hb]
  have low : 3 ≤ (B:ℝ)^120 :=
    hb.trans (le_self_pow₀ ho (by decide : (120:ℕ) ≠ 0))
  have high : (B:ℝ)^120 ≤ T :=
    (pow_le_pow_right₀ ho (by decide : 120 ≤ (3000:ℕ))).trans
      (pow_le_pow_left₀ (by linarith only [ho]) key _)
  have tp := (show (0:ℝ)<3 by norm_num).trans_le (low.trans high)
  have bp := zero_lt_one.trans_le ho
  have bill : 4*c/(3*T) ≤ 3*c/(2*(B:ℝ)^120) := by
    field_simp
    have hc : 0 ≤ c := Ice.logTwo.le
    linarith only [mul_le_mul_of_nonneg_left high hc, mul_nonneg (pow_nonneg bp.le 120) hc]
  have hk : (2*T)^6 ≤ (exponentAt (firstRadius v) : ℝ) := by
    rw [exponentAt]
    push_cast
    exact le_rfl
  have he : T^2 = controllerHeight (atPosition v j) := by
    rw [show T = (firstRadius v:ℝ)^3000 from rfl,←pow_mul]
    rfl
  have result := gain J (low.trans high) hk
  rw [he] at result
  exact result.mono fun _ bound =>
    (mul_le_mul_of_nonneg_left (sub_le_sub_left bill c) (Nat.cast_nonneg _)).trans bound

end UniformDigits.OnePeriod
