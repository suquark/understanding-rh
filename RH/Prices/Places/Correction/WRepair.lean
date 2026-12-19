module
public import RH.Prices.Places.Correction.WInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Either the terminal constant inequalities are inconsistent by a
    positive amount, or all coordinates can be corrected simultaneously.
    The amplification factor is read from the finite elimination. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

def growth : List X → Finset (Line X) → ℝ
  | [],_ => 1
  | i::t,s => budget i s * (1 + growth t (proj i s) * (2 * budget i s))

lemma positive (t : List X) (s : Finset (Line X)) : 0 < growth t s := by
  induction t generalizing s with
  | nil => exact zero_lt_one
  | cons i t ih =>
    rw [growth]
    exact mul_pos (pos i s) (add_pos zero_lt_one
      (mul_pos (ih _) (mul_pos two_pos (pos i s))))

def Gap (s : Finset (Line X)) := ∃ d : ℝ, 0 < d ∧ ∀ (x : X → ℝ) δ, 0 ≤ δ → Fits s x δ → d ≤ δ

def Repair (s : Finset (Line X)) (b : ℝ) :=
  ∀ (x : X → ℝ) δ, 0 ≤ δ → Fits s x δ → ∃ z, Fits s z 0 ∧ ∀ j, |z j - x j| ≤ b*δ

lemma dichotomy (t : List X) (s : Finset (Line X)) (h : Supported s t.toFinset) :
    Gap s ∨ Repair s (growth t s) := by
  induction t generalizing s with
  | nil =>
    have fixed (f : Line X) (hf : f ∈ s) (x : X → ℝ) : f.val x = f.val 0 :=
      f.independent x 0 (fun i => Or.inl (h f hf i (by simp)))
    by_cases done : Fits s 0 0
    · right
      intro x δ hd _
      refine ⟨x,fun f hf => (fixed f hf x).trans_le (done f hf),fun _ => ?_⟩
      simpa using mul_nonneg (positive [] s).le hd
    left
    unfold Fits at done
    push Not at done
    obtain ⟨f,hf,bad⟩ := done
    refine ⟨_,bad,fun x _ _ hx => ?_⟩
    rw [← fixed f hf x]
    exact hx f hf
  | cons i t ih =>
    rw [List.toFinset_cons] at h
    have b := mul_pos two_pos (pos i s)
    rcases ih _ (shrinking i s h) with ⟨d,hd,bad⟩|ok
    · exact Or.inl ⟨_,div_pos hd b,fun x _ hδ hx =>
        (div_le_iff₀' b).mpr (bad x _ (mul_nonneg b.le hδ) (drop i s hx hδ))⟩
    right
    intro x δ hd hx
    have hh := mul_nonneg b.le hd
    obtain ⟨y,hy,e⟩ := ok x _ hh (drop i s hx hd)
    have hη := mul_nonneg (positive t (proj i s)).le hh
    obtain ⟨z,hz,f⟩ := recover i s hx hd hη e hy
    refine ⟨z,hz,fun j => (f j).trans_eq ?_⟩
    rw [growth]
    ring

theorem tolerance (s : Finset (Line X)) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, Fits s x d → ∃ y, Fits s y 0 ∧ ∀ i, |y i-x i| ≤ e := by
  let t := (s.biUnion Line.keys).toList
  have h : Supported s t.toFinset := by
    intro f hf i hi
    exact f.support (fun hk => hi (by simp only [t,Finset.toList_toFinset]
                                      exact Finset.mem_biUnion.mpr ⟨f,hf,hk⟩))
  rcases dichotomy t s h with ⟨d,hd,bad⟩|ok
  · exact ⟨_,half_pos hd,fun x hx => ((half_lt_self hd).not_ge
      (bad x _ (half_pos hd).le hx)).elim⟩
  have a := positive t s
  refine ⟨_,div_pos he a,fun x hx => ?_⟩
  obtain ⟨y,h,f⟩ := ok x _ (div_pos he a).le hx
  exact ⟨y,h,fun i => (f i).trans_eq (mul_div_cancel₀ e a.ne')⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
