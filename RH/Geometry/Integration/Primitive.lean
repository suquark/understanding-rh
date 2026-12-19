module
import RH.Geometry.Integration.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open Set Filter Real Topology
open scoped Classical
namespace ArcCost

/-- The derivative need only be checked between consecutive breakpoints. -/
lemma climb {P f : ℝ → ℝ} (E : Finset ℝ) {a b : ℝ} (h : a ≤ b)
    (hc : ContinuousOn P (Icc a b)) (hd : ∀ x ∈ Ioo a b, x ∉ E → HasDerivAt P (f x) x)
    (hn : ∀ x ∈ Ioo a b, 0 ≤ f x) : P a ≤ P b := by
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    exact SegmentEstimate.rise h hc (fun x hx => hd x hx (by simp)) hn
  | @insert z E _ ih =>
    by_cases k : z ∈ Ioo a b
    · apply le_trans (b:=P z)
      · exact ih k.1.le (hc.mono (Icc_subset_Icc_right k.2.le))
          (fun x hx n => hd x ⟨hx.1,hx.2.trans k.2⟩ (by simp [hx.2.ne,n]))
          (fun x hx => hn x ⟨hx.1,hx.2.trans k.2⟩)
      · exact ih k.2.le (hc.mono (Icc_subset_Icc_left k.1.le))
          (fun x hx n => hd x ⟨k.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',n]))
          (fun x hx => hn x ⟨k.1.trans hx.1,hx.2⟩)
    · apply ih h hc _ hn
      intro x hx n
      have ne : x ≠ z := fun e => k (e ▸ hx)
      exact hd x hx (by simp [ne,n])

def Total (a b : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  ∃ (P : ℝ → ℝ) (E : Finset ℝ), ContinuousOn P (Icc a b) ∧
    (∀ x ∈ Ioo a b, x ∉ E → HasDerivAt P (f x) x) ∧ P b - P a = v

namespace Total
variable {a b v w : ℝ} {f g : ℝ → ℝ}

lemma zero (a b : ℝ) : Total a b (fun _ => 0) 0 :=
  ⟨fun _ => 0,∅,continuousOn_const,fun x _ _ => hasDerivAt_const x _,sub_self _⟩

lemma add (u : Total a b f v) (t : Total a b g w) :
    Total a b (fun x => f x + g x) (v+w) := by
  obtain ⟨P,F,c,d,rfl⟩ := u
  obtain ⟨Q,G,e,h,rfl⟩ := t
  exact ⟨P+Q,F∪G,c.add e,fun x i n =>
    (d x i (fun m => n (Finset.mem_union_left _ m))).add
      (h x i (fun m => n (Finset.mem_union_right _ m))),by simp;ring⟩

lemma scale (u : Total a b f v) (l : ℝ) : Total a b (fun x => l * f x) (l*v) := by
  obtain ⟨P,F,c,d,rfl⟩ := u
  exact ⟨fun x => l * P x,F,continuousOn_const.mul c,fun x i n => (d x i n).const_mul l,
    (mul_sub ..).symm⟩

lemma congr (u : Total a b f v) (h : ∀ x ∈ Ioo a b, f x = g x) : Total a b g v := by
  obtain ⟨P,F,c,d,e⟩ := u
  exact ⟨P,F,c,fun x i n => by rw [← h x i]; exact d x i n,e⟩

lemma compare (u : Total a b f v) (t : Total a b g w)
    (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, f x ≤ g x) : v ≤ w := by
  obtain ⟨P,F,c,d,rfl⟩ := u
  obtain ⟨Q,G,e,j,rfl⟩ := t
  have l := climb (P:=Q-P) (f:=fun x => g x - f x) (F∪G) hab (e.sub c)
    (fun x i n => (j x i (fun m => n (Finset.mem_union_right _ m))).sub
      (d x i (fun m => n (Finset.mem_union_left _ m))))
    (fun x i => sub_nonneg.mpr (h x i))
  simp only [Pi.sub_apply] at l
  linarith only [l]

lemma capped {s k : ℝ} (hk : 0 < k) (hs : k ≤ s) (P : ℝ → ℝ)
    (hc : ContinuousOn P (Icc 0 k)) (hd : ∀ x ∈ Ioo 0 k, HasDerivAt P (f x) x)
    (stop : ∀ x, k < x → x < s → f x = 0) :
    Total 0 s f (P k - P 0) := by
  let q (x : ℝ) := min x k
  refine ⟨P ∘ q,{k},hc.comp (continuous_id.min continuous_const).continuousOn
    (fun _ h => ⟨le_min h.1 hk.le,min_le_right _ _⟩),?_,?_⟩
  · intro x i n
    rcases lt_or_gt_of_ne (show x ≠ k by simpa using n) with l | r
    · apply (hd x ⟨i.1,l⟩).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds l] with y hy
      simp [q,min_eq_left (le_of_lt hy)]
    · rw [stop x r i.2]
      apply (hasDerivAt_const x (P k)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds r] with y hy
      simp [q,min_eq_right (le_of_lt hy)]
  · simp [q,min_eq_right hs,min_eq_left hk.le]
end Total
end ArcCost
