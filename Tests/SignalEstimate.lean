import RH.Bounds.PrimePowers.Readout.SingleShared

/-! A pointwise check for the paper's single descending line.
B is any unchanged background read. Including it permits empty groups. -/
noncomputable section
namespace SignalEstimate
open Finset

def V (f g : ℝ) := max (f-g) 0

theorem row (f g c d : ℝ) (hd : 0 ≤ d) :
    0 ≤ V (f+c+d) (g+c) - V f g ∧ V (f+c+d) (g+c) - V f g ≤ d ∧
    min (f+c+d) (g+c) - min f g + (V (f+c+d) (g+c) - V f g) = c+d := by
  have eq (x y : ℝ) : min x y + V x y = x := by
    unfold V
    rcases le_total x y with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  have le : min f g + c ≤ min (f+c+d) (g+c) := by
    rw [← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right hd) le_rfl
  refine ⟨sub_nonneg.mpr (max_le_max (by linarith) le_rfl),?_,?_⟩ <;>
    linarith only [le,eq f g,eq (f+c+d) (g+c)]

variable {ι : Type} [Fintype ι]

def envelope (B : ℝ) (f g : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun j : Option ι => j.elim B fun i => min (f i) (g i))

theorem grouped (B c d : ℝ) (f g : ι → ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    max (envelope B (fun i => f i+c+d) (fun i => g i+c) - envelope B f g) 0 +
      ∑ i, (V (f i+c+d) (g i+c) - V (f i) (g i)) ≤ c + Fintype.card ι * d := by
  let r (i : ι) := V (f i+c+d) (g i+c) - V (f i) (g i)
  have left (i : ι) (_ : i ∈ univ) : 0 ≤ d - r i :=
    sub_nonneg.mpr (row _ _ _ _ hd).2.1
  have nonneg := add_nonneg hc (sum_nonneg left)
  have upper : envelope B (fun i => f i+c+d) (fun i => g i+c) ≤
      envelope B f g + (c + ∑ i, (d-r i)) := by
    unfold envelope
    refine Finset.sup'_le _ _ ?_
    rintro (_|i) h <;> dsimp
    · exact (le_sup' (fun j : Option ι => j.elim B fun i => min (f i) (g i)) h).trans (le_add_of_nonneg_right nonneg)
    · have h₀ : min (f i) (g i) ≤ envelope B f g := le_sup' (fun j : Option ι => j.elim B fun i => min (f i) (g i)) h
      have h₁ := single_le_sum left (mem_univ i)
      change _ ≤ envelope B f g + _
      linarith only [h₀,h₁, show min (f i+c+d) (g i+c) - min (f i) (g i) + r i = c+d
        from (row _ _ _ _ hd).2.2]
  refine (add_le_add_left (max_le (sub_le_iff_le_add'.mpr upper) nonneg) _).trans_eq ?_
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, add_assoc, sub_add_cancel]

theorem below (B c d : ℝ) (f g : ι → ℝ) (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (gap : ∀ i, f i + c + d ≤ 0 ∧ 0 ≤ g i) :
    envelope B (fun i => f i+c+d) (fun i => g i+c) = envelope B f g ∧
      ∀ i, V (f i+c+d) (g i+c) = V (f i) (g i) := by
  have hz (F G : ι → ℝ) (h : ∀ i, F i ≤ 0) : envelope B F G = B := by
    unfold envelope
    refine le_antisymm (Finset.sup'_le _ _ ?_) (le_sup' (fun j : Option ι => j.elim B fun i => min (F i) (G i)) (mem_univ none))
    rintro (_|i) _
    · exact le_rfl
    · exact (min_le_left ..).trans ((h i).trans hb)
  have orig (i : ι) : f i ≤ 0 := by linarith only [hc,hd,(gap i).1]
  refine ⟨(hz _ _ (fun i => (gap i).1)).trans (hz _ _ orig).symm,fun i => ?_⟩
  unfold V
  rw [max_eq_right (sub_nonpos.mpr ((gap i).1.trans (add_nonneg (gap i).2 hc))),
    max_eq_right (sub_nonpos.mpr ((orig i).trans (gap i).2))]

/-- The cost identity does not extend to the extra descending lines
permitted by the general price theorem. Take F(s)=3s−1, row(s)=5−4s
and side(s)=4−s. The reference subtracts row, although side wins at 1. -/
theorem extra_side :
    let f (s : ℝ) := 3*s-1
    let a (s : ℝ) := 5-4*s
    let g (q s : ℝ) := max (a s) (4-s-q)
    let W (p q s : ℝ) := max 0 (min (f s-p) (g q s))
    let D (p q s : ℝ) := max (f s-p) (g q s) - a s
    f (1/4) < 0 ∧ 0 < g 0 (1/4) ∧
    (1:ℝ)/16 * (16/(1/4)) ≤ 1/(1/4) ∧
    W 0 0 1 - W 1 (1/16) 1 + (D 0 0 1 - D 1 (1/16) 1) = 17/16 := by
  norm_num [min_def,max_def]

#print axioms UniformDigits.Whole.End.Single.shared
#print axioms UniformDigits.BinomialRead.shared
#print axioms extra_side
#print axioms grouped
#print axioms below
end SignalEstimate
end
