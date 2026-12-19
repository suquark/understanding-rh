module
public import RH.Geometry.Width.Fan

/-! The two opposite projections cancel the remaining linear term.
Their common formula at a vertical direction follows by continuity. -/
@[expose] public noncomputable section
namespace RationalWidth
open Filter Topology
open scoped Classical
variable {s : Sites} (hs : s.Nonempty)

def span (x y : ℝ) := support hs x y + support (opposite_nonempty hs) x y
def combined (x y : ℝ) := fan hs x y + fan (opposite_nonempty hs) x y

lemma mirror (x y : ℝ) : support (opposite_nonempty hs) x y = support hs (-x) (-y) := by
  unfold support
  refine (Finset.sup'_image (s:=s) (f:=fun p => -p) (opposite_nonempty hs)
    (fun p => (p 0:ℝ)*x + (p 1:ℝ)*y)).trans ?_
  simp

lemma span_neg (x y : ℝ) : span hs (-x) (-y) = span hs x y := by
  rw [span,span,mirror,mirror,neg_neg,neg_neg,add_comm]

lemma fan_neg (x y : ℝ) : fan hs (-x) (-y) = fan hs x y := by
  rw [fan,fan,abs_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_neg,neg_sub_neg,abs_sub_comm]

lemma combined_neg (x y : ℝ) : combined hs (-x) (-y) = combined hs x y := by
  rw [combined,combined,fan_neg,fan_neg]

lemma cont_support (y : ℝ) : Continuous (fun x => support hs x y) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton p =>
    simp [support]
    fun_prop
  | cons p s h hs ih =>
    simp only [support,Finset.cons_eq_insert,Finset.sup'_insert hs]
    exact Continuous.max (by fun_prop) ih

lemma cont_fan (y : ℝ) : Continuous (fun x => fan hs x y) := by
  unfold fan
  fun_prop

lemma cancel (m : ℝ) (right : ∀ x : ℝ, 0 < x → ∀ y, span hs x y = m*y + combined hs x y) :
    ∀ x y : ℝ, span hs x y = combined hs x y := by
  have vert (y : ℝ) : span hs 0 y = m*y + combined hs 0 y := by
    have a : Continuous (fun x => span hs x y) :=
      (cont_support hs y).add (cont_support (opposite_nonempty hs) y)
    have b : Continuous (fun x => m*y + combined hs x y) :=
      continuous_const.add ((cont_fan hs y).add (cont_fan (opposite_nonempty hs) y))
    have e : (fun x => span hs x y) =ᶠ[𝓝[>] 0] fun x => m*y + combined hs x y :=
      (eventually_mem_nhdsWithin).mono fun x h => right x h y
    exact tendsto_nhds_unique (a.continuousWithinAt (x:=0) (s:=Set.Ioi 0) : Tendsto _ _ _)
      ((b.continuousWithinAt (x:=0) (s:=Set.Ioi 0) : Tendsto _ _ _).congr' e.symm)
  have m0 : m = 0 := by
    have a := span_neg hs 0 1
    have b := combined_neg hs 0 1
    rw [neg_zero,vert,vert] at a
    rw [neg_zero] at b
    linarith only [a,b]
  intro x y
  subst m
  rcases lt_trichotomy x 0 with h|rfl|h
  · simpa only [span_neg,combined_neg,zero_mul,zero_add] using right (-x) (by linarith) (-y)
  · simpa only [zero_mul,zero_add] using vert y
  simpa only [zero_mul,zero_add] using right x h y

theorem directions : ∀ x y : ℝ, span hs x y = combined hs x y := by
  obtain ⟨a,ha⟩ := support_formula hs
  obtain ⟨b,hb⟩ := support_formula (opposite_nonempty hs)
  apply cancel hs (a+b)
  intro x h y
  rw [span,combined,ha x h,hb x h]
  ring

end RationalWidth
