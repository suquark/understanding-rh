module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Duality.Circle
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-! A nonnegative Fourier expansion on one coordinate. To take the average
over all choices of coefficients one needs only the short integer tests. -/

@[expose] public noncomputable section
open MeshCircle Finset
open scoped Classical
namespace MeshFourier

variable {I G : Type} [Fintype I] [Fintype G]

def angle (z : I → ℤ) (v : I → ℝ) : ℝ := ∑ i, (z i : ℝ) * v i

def PositiveBand (h : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (n : T → ℤ) (c : T → ℝ),
    (∀ j, |(n j : ℝ)| < h) ∧ (∀ j, 0 ≤ c j) ∧
    ∀ x, (F x:ℂ) = ∑ j, (c j:ℂ) * phase (n j*x)

private lemma phase_sum (X : Type) [Fintype X] (f : X → ℝ) :
    ∏ i, phase (f i) = phase (∑ i, f i) := by
  have h (s : Finset X) : ∏ i ∈ s, phase (f i) = phase (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, phase_add, ih]
  exact h univ

variable [AddGroup G] {h : ℕ}

private lemma average (u : G → I → ℝ) (t : I → ℝ)
    (hu : ∀ (z : I → ℤ) (g b : G), phase (angle z (u (g+b))) =
      phase (angle z (u g)) * phase (angle z (u b)))
    (ht : ∀ z : I → ℤ, (∀ i, |(z i : ℝ)| < h) →
      (∀ g, phase (angle z (u g)) = 1) → phase (angle z t) = 1)
    (z : I → ℤ) (small : ∀ i, |(z i : ℝ)| < h) :
    ∑ g, phase (angle z (t+u g)) = ∑ g, phase (angle z (u g)) ∧
      0 ≤ (∑ g, phase (angle z (t+u g))).re := by
  have e (g) : phase (angle z (t + u g)) = phase (angle z t) * phase (angle z (u g)) := by
    rw [← phase_add]
    simp [angle,mul_add,sum_add_distrib]
  simp only [e, ← mul_sum]
  by_cases hz : ∀ g, phase (angle z (u g)) = 1
  · simp [ht z small hz,hz]
  push Not at hz
  obtain ⟨b,hb⟩ := hz
  have hn : ∑ g, phase (angle z (u g)) = 0 := by
    have q := Equiv.sum_comp (Equiv.addLeft b) (fun g => phase (angle z (u g)))
    simp only [Equiv.coe_addLeft,hu,← mul_sum] at q
    by_contra hs
    exact hb (mul_right_cancel₀ hs (q.trans (one_mul _).symm))
  simp [hn]

/-- The two conclusions are used with the sine kernel and with one
factor replaced by its cosine difference. -/
theorem translate (u : G → I → ℝ) (t : I → ℝ)
    (hu : ∀ (z : I → ℤ) (g b : G), phase (angle z (u (g+b))) =
      phase (angle z (u g)) * phase (angle z (u b)))
    (ht : ∀ z : I → ℤ, (∀ i, |(z i : ℝ)| < h) →
      (∀ g, phase (angle z (u g)) = 1) → phase (angle z t) = 1)
    (F : I → ℝ → ℝ) (hf : ∀ i, PositiveBand h (F i)) :
    ∑ g, ∏ i, F i ((t+u g) i) = ∑ g, ∏ i, F i (u g i) ∧
      0 ≤ ∑ g, ∏ i, F i ((t+u g) i) := by
  choose T ft n c small nn expand using hf
  let _ := ft
  let k (j : ∀ i, T i) (i : I) := n i (j i)
  let d (j : ∀ i, T i) := ∏ i, c i (j i)
  have row (w : G → I → ℝ) : (∑ g, ∏ i, F i (w g i) : ℝ) =
      ∑ j : ∀ i, T i, d j * (∑ g, phase (angle (k j) (w g))).re := by
    have eq : ((∑ g, ∏ i, F i (w g i) : ℝ):ℂ) =
        ∑ j : ∀ i, T i, (d j:ℂ) * ∑ g, phase (angle (k j) (w g)) := by
      simp only [Complex.ofReal_sum,Complex.ofReal_prod,expand,Fintype.prod_sum,
        prod_mul_distrib,phase_sum,angle,k,d,mul_sum]
      rw [sum_comm]
    simpa only [Complex.ofReal_re,Complex.re_sum,Complex.re_ofReal_mul] using congrArg Complex.re eq
  rw [row (fun g => t+u g), row u]
  have p (j : ∀ i, T i) := average u t hu ht (k j) (fun i => small i (j i))
  exact ⟨sum_congr rfl fun j _ => by rw [(p j).1],
    sum_nonneg fun j _ => mul_nonneg (prod_nonneg fun i _ => nn i (j i)) (p j).2⟩
end MeshFourier
