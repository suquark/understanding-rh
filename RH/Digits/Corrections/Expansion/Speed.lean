module
public import RH.Digits.Corrections.Geometry.Paint
public import RH.Geometry.Width.Cell
import RH.Digits.Recovery.Splitting.Tree

/-! The clock and its wall comparison tolerate the rectangular discretization. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
variable {p : Params} {c : Frame p} (g : Grid c)
variable {P Q : Plane} {n : ℕ} {i j : g.Bin} {ε : ℝ}

lemma pin_box (hne : n ≤ 2 * p.k) (hf : c.Forward n P) (ht : c.Target n P)
    (hb : g.Box ε i P) (he : ε ≤ δ p) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
    -p.a/50 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ 3*p.a/25 := by
  obtain ⟨hell, hlo, hhi⟩ := c.pin hne hf ht
  have hs : P 0 ≤ 1.2 := by linarith only [ht.2.1,(cum_slack p hne).1]
  obtain ⟨z,hz,hcov⟩ := (hb hell.1 hs).1
  have h := g.stamp (by rw [c.ell_shift]; linarith only [hell.1]) hcov
  rw [c.ell_shift,c.shift_fst] at h
  obtain ⟨lo,hi⟩ := abs_le.mp hz
  have lag : 5 * δ p * c.ell P ≤ p.a/10 := by
    linarith only [mul_le_mul_of_nonneg_left hell.2
      (show 0 ≤ δ p by linarith only [rates p]),rates p]
  refine ⟨hell, ?_, ?_⟩
  · unfold Frame.lag
    rcases h.1 with ht' | ht'
    · rw [ht']; linarith only [hlo,rates p]
    · linarith only [he,rates p,ht',hi]
  · unfold Frame.lag
    rcases h.2 with ht' | ht'
    · rw [ht']; linarith only [hhi,rates p]
    · linarith only [he,rates p,ht',lo,lag]

lemma speed_box (he : ε ≤ δ p) (hn : n < 2 * p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
    (hj : g.Box ε j P) (hi : g.Box ε i (Q + P)) :
    (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
    (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) := by
  have hp := (g.pin_box hn.le hf ((c.step hq).2 ht) hj he).2
  have hr := g.pin_box hn ((c.step hq).1 hf) ht hi he
  have htime : g.time j ∈ Set.Icc (0 : ℝ) 2 := by
    constructor <;> linarith only [g.time_bounds j, rates p]
  have hl := ((c.letter_geometry hq).2.2 _ htime).2
  have hid := c.lag_sep (g.time j) (g.time i) (Q + P)
  rw [c.lag_add] at hid
  have hell : 0 < c.ell (Q + P) := by linarith only [hr.1.1]
  constructor
  · intro hs
    apply (mul_lt_mul_iff_left₀ hell).mp
    have ha := (rates p).2.2.1
    linarith only [hid, hl.1 hs, hp.2, hr.2.1, ha, mul_le_mul_of_nonneg_left hr.1.1 ha.le]
  · intro hs
    apply (mul_le_mul_iff_left₀ hell).mp
    have hb : 0 ≤ p.b := by linarith only [rates p]
    linarith only [hid, hl.2 hs, hp.1, hr.2.2, rates p, mul_le_mul_of_nonneg_left hr.1.2 hb]

lemma gap_box (he : ε ≤ δ p)
    (hy : c.Anchor P) (ht : c.Target 0 P) (hj : g.Box ε j P)
    (hi : i ∈ g.ends) : 2*p.k*p.a ≤ g.time i - g.time j := by
  obtain ⟨hell, ha, _⟩ := g.pin_box (by omega) (c.anchor_forward hy) ht hj he
  have hp : 0 < c.ell P := by linarith only [hell]
  have hy' := (c.ell_anchor (c.anchor_interior hy ht)).1
  have htime : g.time j ≤ 1 + p.a/40 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    unfold Frame.lag at ha
    linarith only [ha,hy',mul_le_mul_of_nonneg_left hell.1 (rates p).2.2.1.le]
  rw [two_k_mul_a]
  linarith only [g.end_time_ge hi,htime,rates p]

lemma end_box (hi : g.Box ε i P)
    (hs : P 0 ∈ Set.Icc (0.9:ℝ) 1.1) (hw : c.Iw.interior P) : i ∈ g.ends := by
  have ht := c.endpoint_target hs hw
  have he : 0.8 ≤ c.ell P := by linarith only [ht.1,(cum_slack p (i := 2*p.k) le_rfl).1]
  exact (hi he (by linarith only [hs.2])).2 hw

def bill (walls : g.Bin → Cell) : ℝ := ∑ i,
  ((walls i).support c.shiftDir + (walls i).support (-c.shiftDir))

theorem bill_nonneg (walls : g.Bin → Cell) : 0 ≤ g.bill walls :=
  Finset.sum_nonneg fun _ _ => add_nonneg (Cell.support_nonneg_apply ..) (Cell.support_nonneg_apply ..)

lemma unique_box {walls : g.Bin → Cell}
    (hw : ∀ i P, P ∉ g.fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P)
    (hε : 2*ε*g.bill walls ≤ 1/4) (ht : c.Target 0 P)
    (hi : (walls i).support P ≤ 3/4) (hj : g.Box ε j P) : i = j := by
  have he : 0.8 ≤ c.ell P := by simpa using ht.1
  have hs : P 0 ≤ 1.2 := by simpa using ht.2.1
  obtain ⟨z,hz,hcov⟩ := (hj he hs).1
  refine g.fan.unique (i := i) ?_ hcov
  by_contra bad
  have lim : (walls i).support (c.shift P z) ≤ 1 := by
    apply (walls i).support_le.mpr
    intro u hu
    have ux : |⟪u, c.shiftDir⟫| ≤ g.bill walls := by
      have part : (walls i).support c.shiftDir + (walls i).support (-c.shiftDir) ≤ g.bill walls :=
        Finset.single_le_sum (f := fun i => (walls i).support c.shiftDir +
          (walls i).support (-c.shiftDir)) (fun _ _ =>
            add_nonneg (Cell.support_nonneg_apply ..) (Cell.support_nonneg_apply ..))
            (Finset.mem_univ i)
      have h1 := (walls i).inner_le_support hu c.shiftDir
      have h2 := (walls i).inner_le_support hu (-c.shiftDir)
      rw [inner_neg_right] at h2
      rw [abs_le]
      constructor <;> linarith only [part, h1,h2,(walls i).support_nonneg_apply c.shiftDir,
        (walls i).support_nonneg_apply (-c.shiftDir)]
    have small := (mul_le_mul hz ux (abs_nonneg _) ((abs_nonneg _).trans hz)).trans hε
    rw [← abs_mul] at small
    unfold Frame.shift
    rw [inner_add_right, real_inner_smul_right]
    linarith only [le_of_abs_le small,(walls i).inner_le_support hu P,hi]
  have h := (c.tiny (Frame.tiny_letter ((hw _ _ bad).trans lim))).2.1
  rw [c.ell_shift] at h
  linarith only [he,le_of_abs_le h,rates p]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid
