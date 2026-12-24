module
public import RH.Tensor.Duality.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Sine weights on the open integer interval (0,h). The cosine
recurrence leaves just two nonnegative coefficients at the endpoints. -/
@[expose] public noncomputable section
open MeshCircle Finset
namespace MeshFourier

def theta (h : ℕ) := Real.pi / (h:ℝ)
def sine (h j : ℕ) := Real.sin (j * theta h)
def F (h : ℕ) (x : ℝ) :=
  ∑ i : Fin (h-1), (sine h (i.val+1):ℂ) * phase (((i.val:ℝ)+1)*x)
def G (h : ℕ) (x : ℝ) := ‖F h x‖^2
def defect (h : ℕ) (x : ℝ) := 2 * (phase x).re - 2 * Real.cos (theta h)

variable {h : ℕ}

lemma pos_sine (hh : 2 ≤ h) (j : ℕ) (lo : 0 < j) (hi : j < h) : 0 < sine h j := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have jp : 0 < (j:ℝ) := by exact_mod_cast lo
  apply Real.sin_pos_of_pos_of_lt_pi (by unfold theta; positivity)
  rw [theta,←mul_div_assoc,div_lt_iff₀ hp,mul_comm]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hi) Real.pi_pos

private lemma adjacent (h i : ℕ) :
    sine h (i+2) + sine h i = 2 * Real.cos (theta h) * sine h (i+1) := by
  unfold sine
  rw [show ((↑(i+2:ℕ):ℝ) * theta h) = (↑(i+1:ℕ):ℝ)*theta h + theta h by push_cast;ring,
      Real.sin_add]
  have e : Real.sin ((i:ℝ)*theta h) =
      Real.sin ((↑(i+1:ℕ):ℝ)*theta h) * Real.cos (theta h) -
      Real.cos ((↑(i+1:ℕ):ℝ)*theta h) * Real.sin (theta h) := by
    rw [← Real.sin_sub]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- Multiplication by the cosine difference is a difference of
successive boundary terms. -/
theorem endpoints (hh : 2 ≤ h) (x : ℝ) :
    (defect h x:ℂ) * F h x =
      (sine h 1:ℂ) * (1 + phase (h*x)) := by
  let P (i : ℕ) := phase (i*x)
  let B (i : ℕ) := (sine h (i+1):ℂ)*P i - (sine h i:ℂ)*P (i+1)
  have low : B 0 = (sine h 1:ℂ) := by simp [B,P,sine]
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have ht : (h:ℝ) * theta h = Real.pi := by unfold theta; field_simp
  have top : sine h h = 0 := by rw [sine,ht,Real.sin_pi]
  have last : sine h (h-1) = sine h 1 := by
    rw [sine,sine, Nat.cast_one,one_mul, Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one,
      sub_mul,ht,one_mul,Real.sin_pi_sub]
  have high : B (h-1) = -(sine h 1:ℂ)*P h := by
    unfold B
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h),top,last]
    simp
  have step (i : ℕ) :
      (defect h x:ℂ) * ((sine h (i+1):ℂ) * P (i+1)) = B i - B (i+1) := by
    have w : ((2 * (phase x).re:ℝ):ℂ) = phase x + phase (-x) := by
      rw [← Complex.add_conj,← Complex.star_def,phase_conj]
    have a : (phase x + phase (-x)) * P (i+1) = P (i+2) + P i := by
      simp only [P,add_mul,←phase_add]
      congr 2 <;> push_cast <;> ring
    have b := congrArg Complex.ofReal (adjacent h i)
    rw [Complex.ofReal_add] at b
    rw [defect,Complex.ofReal_sub,w]
    unfold B
    change _ = _ - ((sine h (i+2):ℂ) * P (i+1) - (sine h (i+1):ℂ) * P (i+2))
    rw [mul_assoc] at b
    push_cast at b ⊢
    linear_combination (sine h (i+1):ℂ) * a + P (i+1) * b
  unfold F
  rw [mul_sum]
  have e : ∀ i : Fin (h-1), (defect h x:ℂ) * ((sine h (i.val+1):ℂ) *
      phase (((i.val:ℝ)+1)*x)) = B i.val - B (i.val+1) := by
    intro i
    simpa only [P,Nat.cast_add,Nat.cast_one] using step i.val
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => B i - B (i+1)),sum_range_sub',low,high]
  unfold P
  ring

/-- If F is multiplied by the conjugate sine sum, the frequencies come
from subtracting 1,...,h-1 from one of the integers 0,...,h. -/
private theorem band_aux (hh : 2 ≤ h) {T : Type} [Fintype T] (n : T → ℕ) (w : T → ℝ)
    (small : ∀ j, n j ≤ h) (nn : ∀ j, 0 ≤ w j) (f : ℝ → ℝ)
    (eq : ∀ x, (f x:ℂ) = (∑ i, (w i:ℂ)*phase (n i*x))*star (F h x)) :
    PositiveBand h f := by
  refine ⟨T × Fin (h-1),inferInstance,
    fun a => ((n a.1:ℕ):ℤ) - ((a.2.val:ℤ)+1),
    fun a => w a.1 * sine h (a.2.val+1),?_,?_,?_⟩
  · intro a
    have m := small a.1
    have s := a.2.isLt
    exact_mod_cast (show |(n a.1:ℤ) - ((a.2.val:ℤ)+1)| < (h:ℤ) from by
      rw [abs_lt];omega)
  · exact fun a => mul_nonneg (nn a.1) (pos_sine hh _ (by omega) (by omega)).le
  intro x
  rw [eq]
  simp only [F,star_sum,star_mul,phase_conj,Fintype.sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Complex.star_def,Complex.conj_ofReal]
  push_cast
  rw [sub_mul,sub_eq_add_neg,phase_add]
  ring

theorem sine_band (hh : 2 ≤ h) : PositiveBand h (G h) := by
  refine band_aux hh (fun i : Fin (h-1) => i.val+1)
    (fun i => sine h (i.val+1)) (fun i => by omega)
    (fun i => (pos_sine hh _ (by omega) (by omega)).le) _ ?_
  intro x
  rw [G,Complex.sq_norm,← Complex.mul_conj,← Complex.star_def]
  simp only [F,Nat.cast_add,Nat.cast_one]

theorem end_band (hh : 2 ≤ h) : PositiveBand h (fun x => defect h x * G h x) := by
  refine band_aux hh (fun i : Bool => if i then h else 0)
    (fun _ => sine h 1) (fun i => by cases i <;> simp)
    (fun _ => (pos_sine hh _ (by decide) (by omega)).le) _ ?_
  intro x
  rw [Complex.ofReal_mul,G,Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,
    ← mul_assoc,endpoints hh]
  congr 1
  simp
  ring

lemma at_zero (hh : 2 ≤ h) : 0 < G h 0 := by
  have f : (F h 0).re = ∑ i : Fin (h-1), sine h (i.val+1) := by
    simp [F,Complex.re_sum]
  have n : (F h 0).re ≠ 0 := by
    rw [f]
    exact (sum_pos (fun i _ => pos_sine hh _ (by omega) (by omega))
      ⟨⟨0,by omega⟩, mem_univ _⟩).ne'
  exact pow_pos (norm_pos_iff.mpr (fun eq => n (by rw [eq,Complex.zero_re]))) _


end MeshFourier
