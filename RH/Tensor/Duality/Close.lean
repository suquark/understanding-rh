module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Duality.Sine
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Total distance to the nearest integer vector from one weighted average.
There is no repetition of the kernel and no bound on the size of the group. -/
@[expose] public noncomputable section
open MeshCircle Finset
open scoped Classical
namespace MeshFourier

variable {I H : Type} [Fintype I] [Fintype H] [AddGroup H] {h : ℕ}

theorem nonnegative_total (u : H → I → ℝ) (t : I → ℝ) (hh : 2 ≤ h)
    (zero : u 0 = 0)
    (hu : ∀ (z : I → ℤ) (g b : H), phase (angle z (u (g+b))) =
      phase (angle z (u g)) * phase (angle z (u b)))
    (ht : ∀ z : I → ℤ, (∀ i, |(z i : ℝ)| < h) →
      (∀ g, phase (angle z (u g)) = 1) → phase (angle z t) = 1) :
    ∃ g, 0 ≤ ∑ i, defect h ((t + u g) i) := by
  let w (g : H) := ∏ i, G h ((t+u g) i)
  have nn (g) : 0 ≤ w g := prod_nonneg fun _ _ => sq_nonneg _
  have pos : 0 < ∑ g, w g := by
    unfold w
    rw [(translate u t hu ht (fun _ => G h) (fun _ => sine_band hh)).1]
    refine sum_pos' (fun _ _ => prod_nonneg fun _ _ => sq_nonneg _) ⟨0,mem_univ _,?_⟩
    simp only [zero,Pi.zero_apply]
    exact prod_pos fun _ _ => at_zero hh
  have single (i : I) : 0 ≤ ∑ g, defect h ((t + u g) i) * w g := by
    let f (j : I) (x : ℝ) := (if j=i then defect h x else 1) * G h x
    have s (j) : PositiveBand h (f j) := by
      by_cases e : j = i
      · simpa only [f,e,ite_true] using end_band hh
      · simpa [f,e] using sine_band hh
    have a := (translate u t hu ht f s).2
    simp only [f,prod_mul_distrib] at a
    simpa [w] using a
  have both : 0 ≤ ∑ g, (∑ i, defect h ((t + u g) i)) * w g := by
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_nonneg fun i _ => single i
  by_contra! fail
  obtain ⟨b,hb⟩ : ∃ b, 0 < w b := by
    by_contra! low
    exact pos.not_ge (sum_nonpos fun g _ => low g)
  have bad : (∑ g, (∑ i, defect h ((t + u g) i)) * w g) < ∑ _g : H, (0:ℝ) :=
    sum_lt_sum (fun g _ => mul_nonpos_of_nonpos_of_nonneg (fail g).le (nn g))
      ⟨b, mem_univ _, mul_neg_of_neg_of_pos (fail b) hb⟩
  exact both.not_gt (by simpa using bad)

private lemma edge_bound (h : ℕ) :
    2 - 2 * Real.cos (theta h) ≤ 16 / (h:ℝ)^2 := by
  have e := Real.sin_sq_eq_half_sub (theta h / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  have p := Real.sin_sq_le_sq (x:=theta h / 2)
  calc
    _ ≤ (theta h)^2 := by nlinarith only [p,e]
    _ = Real.pi ^ 2 / (h:ℝ)^2 := div_pow _ _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      (by nlinarith only [Real.pi_lt_four, Real.pi_pos]) (sq_nonneg _)

lemma near (v : I → ℝ) (ok : 0 ≤ ∑ i, defect h (v i)) :
    ∑ i, |v i - round (v i)| ≤ (Fintype.card I:ℝ) / h := by
  have term (i : I) : 16 * (v i - round (v i))^2 + defect h (v i) ≤ 16 / (h:ℝ)^2 := by
    unfold defect
    linarith only [gap (v i),edge_bound h]
  have sq := sum_le_sum (s:=univ) (fun i _ => term i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at sq
  have s2 : (∑ i, (v i - round (v i))^2) ≤ Fintype.card I / (h:ℝ)^2 := by
    rw [show (Fintype.card I:ℝ) * (16 / (h:ℝ)^2) = 16 * (Fintype.card I / (h:ℝ)^2) by ring] at sq
    linarith only [sq,ok]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |v i - round (v i)|)
  simp only [one_mul,one_pow,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  apply le_of_sq_le_sq _ (by positivity)
  exact cs.trans ((mul_le_mul_of_nonneg_left s2 (by positivity)).trans_eq
    (by ring))

/-- The translate meets the ℓ¹ ball of radius d/h about the integer lattice. -/
theorem close (u : H → I → ℝ) (t : I → ℝ) (hh : 2 ≤ h)
    (zero : u 0 = 0)
    (hu : ∀ (z : I → ℤ) (g b : H), phase (angle z (u (g+b))) =
      phase (angle z (u g)) * phase (angle z (u b)))
    (ht : ∀ z : I → ℤ, (∀ i, |(z i : ℝ)| < h) →
      (∀ g, phase (angle z (u g)) = 1) → phase (angle z t) = 1) :
    ∃ (g : H) (d : I → ℤ),
      (∑ i, |(t + u g) i - d i|) ≤ (Fintype.card I:ℝ) / h ∧
      ∀ i, |(t + u g) i - d i| ≤ 1/2 := by
  obtain ⟨g,ok⟩ := nonnegative_total u t hh zero hu ht
  exact ⟨g,fun i => round ((t + u g) i),near _ ok,fun i => abs_sub_round _⟩

end MeshFourier
