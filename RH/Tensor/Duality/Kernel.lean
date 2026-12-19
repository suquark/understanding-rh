module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Duality.Circle
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-! One box of frequencies, raised to a power. The constant term on the
original group controls the sum on every translate passing the short tests. -/

@[expose] public noncomputable section
open MeshCircle Finset
open scoped Classical
namespace MeshFourier

variable {I G : Type} [Fintype I] [Fintype G]

def angle (z : I → ℤ) (v : I → ℝ) : ℝ := ∑ i, (z i : ℝ) * v i

def band (m : ℕ) (r : ℝ) := ∑ a : Fin m, phase ((a.val:ℝ)*r)
def power (m k : ℕ) (v : I → ℝ) : ℝ := (∏ i, ‖band m (v i)‖^2)^k

private lemma band_sq (m : ℕ) (r : ℝ) :
    ((‖band m r‖^2:ℝ):ℂ) =
      ∑ a : Fin m × Fin m, phase (((a.1.val:ℝ) - a.2.val)*r) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def]
  simp only [band, star_sum, phase_conj, Fintype.sum_mul_sum, Fintype.sum_prod_type,
    sub_eq_add_neg, add_mul, neg_mul, phase_add]

private lemma phase_sum (X : Type) [Fintype X] (f : X → ℝ) :
    ∏ i, phase (f i) = phase (∑ i, f i) := by
  have h (s : Finset X) : ∏ i ∈ s, phase (f i) = phase (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, phase_add, ih]
  exact h univ

private def freq {m k : ℕ} (z : Fin k → I → Fin m × Fin m) (i : I) : ℤ :=
  ∑ j, ((z j i).1.val : ℤ) - ∑ j, ((z j i).2.val : ℤ)

omit [Fintype I] in
private lemma freq_bound {m k : ℕ} (z : Fin k → I → Fin m × Fin m) (i : I) :
    |(freq z i : ℝ)| ≤ (m:ℝ) * k := by
  have h (a : Fin k → Fin m) : (∑ j, ((a j).val:ℤ)) ∈ Set.Icc 0 ((m:ℤ)*k) := by
    refine ⟨sum_nonneg fun _ _ => by positivity, ?_⟩
    simpa [mul_comm] using sum_le_card_nsmul univ (fun j => ((a j).val:ℤ)) (m:ℤ)
      (fun j _ => Int.ofNat_le.mpr (a j).isLt.le)
  obtain ⟨lo,hi⟩ := h (fun j => (z j i).1)
  obtain ⟨lo',hi'⟩ := h (fun j => (z j i).2)
  exact_mod_cast (show |freq z i| ≤ (m:ℤ)*k from abs_le.mpr (by unfold freq; omega))

private lemma expansion (m k : ℕ) (v : I → ℝ) :
    (power m k v : ℂ) =
      ∑ z : Fin k → I → Fin m × Fin m, phase (angle (freq z) v) := by
  rw [power,Complex.ofReal_pow,Complex.ofReal_prod,
      ← show (∏ _ : Fin k, ∏ i, ((‖band m (v i)‖^2:ℝ):ℂ)) =
        (∏ i, ((‖band m (v i)‖^2:ℝ):ℂ))^k by simp]
  simp only [band_sq, Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  simp only [phase_sum, angle, freq, Int.cast_sub, Int.cast_sum, Int.cast_natCast,
    ← sum_sub_distrib, sum_mul]
  rw [sum_comm]

variable [AddGroup G]

/-- Compare the two sums mode by mode. -/
theorem translate (u : G → I → ℝ) (t : I → ℝ) (m k : ℕ)
    (hu : ∀ (z : I → ℤ) (g h : G), phase (angle z (u (g+h))) =
      phase (angle z (u g)) * phase (angle z (u h)))
    (ht : ∀ z : I → ℤ, (∀ i, |(z i : ℝ)| ≤ (m:ℝ)*k) →
      (∀ g, phase (angle z (u g)) = 1) → phase (angle z t) = 1) :
    ∑ g, power m k (t + u g) = ∑ g, power m k (u g) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, expansion]
  rw [sum_comm, sum_comm (f := fun g z => phase (angle (freq z) (u g)))]
  apply sum_congr rfl
  intro a _
  let z := freq a
  have e (g) : phase (angle z (t + u g)) = phase (angle z t) * phase (angle z (u g)) := by
    rw [← phase_add]
    simp [angle,mul_add,sum_add_distrib]
  change (∑ g, phase (angle z (t+u g))) = _
  simp only [e, ← mul_sum]
  by_cases h : ∀ g, phase (angle z (u g)) = 1
  · rw [ht z (freq_bound a) h, one_mul]
  push Not at h
  obtain ⟨b,hb⟩ := h
  have hn : ∑ g, phase (angle z (u g)) = 0 := by
    have q := Equiv.sum_comp (Equiv.addLeft b) (fun g => phase (angle z (u g)))
    simp only [Equiv.coe_addLeft,hu,← mul_sum] at q
    by_contra hs
    exact hb (mul_right_cancel₀ hs (q.trans (one_mul _).symm))
  change _ = ∑ g, phase (angle z (u g))
  rw [hn, mul_zero]

end MeshFourier
