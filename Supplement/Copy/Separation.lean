import Supplement.Copy.Cuts
import Supplement.Copy.Expense

/-! Both word tables use exactly the price family and inputs of the ordinary RH proof. Every cut is the same up to row and column permutations, but the additional prices differ. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open Finset Filter Real Flat.Cap PlanarPrice Certified.Watch
open UniformDigits BinaryInitial
open scoped Classical RealInnerProductSpace
namespace Permuted

variable {Ω : Type*} {G : Filter Ω} {n : ℕ} {H : ℝ}

def increase (J : Ice G (ZMod 2)) (H : ℝ) (Z : Input n → Word n) (u : Ω) :=
  J.center (start n H ⊔ View.copy tip Z) u - J.center (start n H) u

theorem alternative {m : ℕ} (J : Ice G (ZMod 2)) (hh : 1 ≤ H)
    (σ : Sorting n → Sorting n) (bound : (univ.image σ).card ≤ 8^m) :
    ∀ᶠ u in G, increase J H (target σ) u ≤ m * log 2 / (2*H) := by
  let V := start n H
  let W := V ⊔ View.copy tip (target σ)
  simp only [increase,J.fixed_center]
  apply J.closed.le
    (f := .sub (.var (PriceDescent.Live.of W.center.layout _ (Ice.center_live W)))
               (.var (PriceDescent.Live.of V.center.layout _ (Ice.center_live V))))
    (g := .fixed (m * log 2 / (2*H)))
  intro δ hδ
  filter_upwards [cheap_budget m J hh σ bound hδ] with u h
  rw [J.fixed_center,J.fixed_center] at h
  exact h

theorem separation {T : ℝ} (ht : 3 ≤ T) {k : ℕ} (hk : (2*T)^6 ≤ (k:ℝ)) :
    let n := OnePeriod.count k
    ∃ σ : Sorting n → Sorting n, (univ.image σ).card ≤ 8^n ∧
      Single σ ∧ Matched σ ∧
      ∀ J : Ice G (ZMod 2), ∀ᶠ u in G,
        n * (log 2 - 4*log 2/(3*T)) ≤ increase J (T^2) (word n) u ∧
        increase J (T^2) (target σ) u ≤ n*log 2/(2*T^2) := by
  intro n
  obtain ⟨σ,small,counts,cuts⟩ := identical_cuts n
  exact ⟨σ,small,counts,cuts,fun J => (OnePeriod.gain J ht hk).and
    (alternative J (one_le_pow₀ (by linarith : 1 ≤ T)) σ small)⟩

theorem at_ten (k : ℕ) (hk : 20^6 ≤ k) (J : Ice G (ZMod 2)) :
    let n := OnePeriod.count k
    ∃ σ : Sorting n → Sorting n, ∀ᶠ u in G,
      170*increase J (10^2) (target σ) u < increase J (10^2) (word n) u := by
  have h : ((2:ℝ)*10)^6 ≤ k := by norm_num; exact_mod_cast hk
  obtain ⟨σ,_,_,_,e⟩ := separation (G:=G) (by norm_num : (3:ℝ) ≤ 10) h
  refine ⟨σ,?_⟩
  filter_upwards [e J] with u p
  have n0 : 0 < OnePeriod.count k := by unfold OnePeriod.count; exact pow_pos (by decide) _
  have v := mul_pos (Nat.cast_pos.mpr n0 : (0:ℝ) < OnePeriod.count k) Ice.logTwo
  have a := p.1
  have b := p.2
  rw [show Real.log 2 - 4 * Real.log 2 / (3 * 10) = 13/15 * Real.log 2 by ring] at a
  rw [show (2:ℝ) * 10^2 = 200 by norm_num] at b
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 170)) ?_
  apply lt_of_lt_of_le _ a
  calc
    _ = (170/200 : ℝ) * (OnePeriod.count k * log 2) := by ring
    _ < (13/15 : ℝ) * (OnePeriod.count k * log 2) := mul_lt_mul_of_pos_right (by norm_num) v
    _ = _ := by ring

end Permuted
end
