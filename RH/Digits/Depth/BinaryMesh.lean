import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The convex broken line for selecting a square grid cell. The increment in slope at a knot
is ηχ. The nearest interior knot is at most χ/2 from the mean.
-/

namespace UniformDigits.BinaryMesh
noncomputable section
open Finset

def pos (x : ℝ) := max x 0
def knot (χ : ℝ) (d : ℕ) := 1 + d * χ
def value (M : ℕ) (η χ t : ℝ) :=
  (1 - 4*η) * t - η + (η*χ) * ∑ d ∈ Ico 1 M, pos (t - knot χ d)

variable {M : ℕ} {η χ x y t : ℝ}

theorem piece (a : ℝ) (h : x+y = 2*t) :
    pos (x-a) + pos (y-a) - 2*pos (t-a) = pos (|x-t| - |t-a|) := by
  unfold pos
  rcases le_total t x with hx|hx <;> rcases le_total a t with ha|ha
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-t), abs_of_nonneg (by linarith : 0 ≤ t-a),
        max_eq_left (by linarith : 0 ≤ x-a), max_eq_left (by linarith : 0 ≤ t-a)]
    rcases le_total a y with h'|h'
    · rw [max_eq_left (by linarith : 0 ≤ y-a), max_eq_right (by linarith)]
      linarith
    · rw [max_eq_right (by linarith : y-a ≤ 0), max_eq_left (by linarith)]
      linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-t), abs_of_nonpos (by linarith : t-a ≤ 0),
        max_eq_right (by linarith : y-a ≤ 0), max_eq_right (by linarith : t-a ≤ 0),
        show x-t - -(t-a)=x-a by ring]
    ring
  · rw [abs_of_nonpos (by linarith : x-t ≤ 0), abs_of_nonneg (by linarith : 0 ≤ t-a),
        max_eq_left (by linarith : 0 ≤ y-a), max_eq_left (by linarith : 0 ≤ t-a)]
    rcases le_total a x with h'|h'
    · rw [max_eq_left (by linarith : 0 ≤ x-a), max_eq_right (by linarith)]
      linarith
    · rw [max_eq_right (by linarith : x-a ≤ 0), max_eq_left (by linarith)]
      linarith
  · rw [abs_of_nonpos (by linarith : x-t ≤ 0), abs_of_nonpos (by linarith : t-a ≤ 0),
        max_eq_right (by linarith : x-a ≤ 0), max_eq_right (by linarith : t-a ≤ 0),
        show -(x-t) - -(t-a)=y-a by linarith]
    ring

theorem excess (M : ℕ) (η χ : ℝ) (h : x+y = 2*t) :
    value M η χ x + value M η χ y - 2*value M η χ t =
      η*χ * ∑ d ∈ Ico 1 M, pos (|x-t| - |t-knot χ d|) := by
  simp_rw [← piece _ h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  unfold value
  rw [show y = 2*t-x by linarith]
  ring

theorem convex (M : ℕ) (he : 0 ≤ η) (hc : 0 ≤ χ) (x y : ℝ) :
    2 * value M η χ ((x+y)/2) ≤ value M η χ x + value M η χ y := by
  rw [← sub_nonneg, excess M η χ (by ring : x+y = 2*((x+y)/2))]
  exact mul_nonneg (mul_nonneg he hc) (sum_nonneg fun _ _ => le_max_right _ _)

theorem nearby (hc : 0 < χ) (hm : M*χ = 1) (hlo : 1+χ ≤ t) (hhi : t ≤ 2-χ) :
    ∃ d ∈ Ico 1 M, |t-knot χ d| ≤ χ/2 := by
  let d := ⌊(t-1+χ/2)/χ⌋₊
  have ha : (d:ℝ) ≤ (t-1+χ/2)/χ := Nat.floor_le (div_nonneg (by linarith) hc.le)
  have hb : (t-1+χ/2)/χ < (d:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hc] at ha
  rw [div_lt_iff₀ hc] at hb
  refine ⟨d, mem_Ico.mpr ⟨?_,?_⟩, ?_⟩
  · by_contra! hz
    have hd : d = 0 := by omega
    rw [hd, Nat.cast_zero] at hb
    linarith
  · have hv : (d:ℝ) < M := lt_of_mul_lt_mul_right (by linarith) hc.le
    exact_mod_cast hv
  · rw [knot, abs_le]
    constructor <;> linarith

theorem close (he : 0 < η) (hc : 0 < χ) (hm : M*χ = 1) (hstep : χ ≤ η/4)
    (x y t : ℝ) (h : x+y = 2*t) (hl : 1+η/4 ≤ t) (hu : t ≤ 2-η/4)
    (small : value M η χ x + value M η χ y < 2*value M η χ t + η*χ^2) :
    |x-t| < 3*χ/2 ∧ |y-t| < 3*χ/2 ∧ |x/(2*t)-1/2| < 3*χ/4 := by
  obtain ⟨d,hd,hd'⟩ := nearby hc hm (by linarith : 1+χ ≤ t) (by linarith)
  have hΔ : |x-t| < 3*χ/2 := by
    by_contra! hf
    have hx : χ ≤ ∑ i ∈ Ico 1 M, pos (|x-t| - |t-knot χ i|) := calc
      _ ≤ |x-t| - |t-knot χ d| := by linarith
      _ ≤ pos (|x-t| - |t-knot χ d|) := le_max_left _ _
      _ ≤ _ := single_le_sum (f := fun i => pos (|x-t| - |t-knot χ i|))
        (fun _ _ => le_max_right _ _) hd
    have hsum := mul_le_mul_of_nonneg_left hx (mul_nonneg he.le hc.le)
    rw [← excess M η χ h] at hsum
    linarith
  refine ⟨hΔ, by rw [show y-t = -(x-t) by linarith, abs_neg]; exact hΔ, ?_⟩
  have ht : 0 < t := by linarith
  have hv : x/(2*t)-1/2 = (x-t)/(2*t) := by
    field_simp
  rw [hv, abs_div, abs_of_pos (by positivity : 0 < 2*t), div_lt_iff₀ (by positivity)]
  nlinarith only [hΔ,mul_le_mul_of_nonneg_right (show 1 ≤ t by linarith) hc.le]


theorem increments (he : 0 ≤ η) (hc : 0 ≤ χ) (hm : M*χ = 1) (hxy : x ≤ y) :
    (1-4*η)*(y-x) ≤ value M η χ y - value M η χ x ∧
    value M η χ y - value M η χ x ≤ (1-3*η)*(y-x) := by
  let f := fun (d : ℕ) => pos (y-knot χ d) - pos (x-knot χ d)
  have hid : value M η χ y - value M η χ x = (1-4*η)*(y-x) +
      η*χ * ∑ d ∈ Ico 1 M, f d := by
    simp only [value, f, sum_sub_distrib]
    ring
  rw [hid]
  constructor
  · apply le_add_of_nonneg_right
    exact mul_nonneg (by positivity) (sum_nonneg fun d _ =>
      sub_nonneg.mpr (max_le_max (sub_le_sub_right hxy _) le_rfl))
  · have hi : ∑ d ∈ Ico 1 M, f d ≤ (M : ℝ)*(y-x) := calc
      _ ≤ ∑ _d ∈ Ico 1 M, (y-x) := by
        refine sum_le_sum fun d _ => ?_
        unfold f pos
        rw [sub_le_iff_le_add]
        apply max_le
        · linarith only [le_max_left (x-knot χ d) 0]
        · linarith only [hxy, le_max_right (x-knot χ d) 0]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sub_nonneg.mpr hxy)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ η*χ))).trans_eq ?_
    calc
      _ = (1-4*η)*(y-x)+η*(M*χ)*(y-x) := by ring
      _ = _ := by rw [hm]; ring

theorem lip (he : 0 ≤ η) (hc : 0 ≤ χ) (hm : M*χ = 1) (ht : 4*η ≤ 1) (x y : ℝ) :
    value M η χ x - value M η χ y ≤ |x-y| := by
  rcases le_total x y with h|h
  · have h' := (increments he hc hm h).1
    linarith [abs_nonneg (x-y), mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (increments he hc hm h).2.trans (mul_le_of_le_one_left (sub_nonneg.mpr h) (by linarith))

theorem value_one (M : ℕ) (η : ℝ) (hc : 0 ≤ χ) : value M η χ 1 = 1-5*η := by
  have h (d : ℕ) (_hd : d ∈ Ico 1 M) : pos (1-knot χ d) = 0 := by
    rw [pos, max_eq_right]
    simp only [knot]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hc]
  rw [value, sum_eq_zero h]
  ring

theorem interval (he : 0 ≤ η) (hc : 0 ≤ χ) (hm : M*χ = 1) (t : ℝ) (ht : 1 ≤ t) :
    (1-6*η)*t ≤ value M η χ t ∧ value M η χ t ≤ t := by
  have hd := increments he hc hm ht
  rw [value_one _ _ hc] at hd
  constructor <;> nlinarith [hd.1,hd.2]

end
end UniformDigits.BinaryMesh
