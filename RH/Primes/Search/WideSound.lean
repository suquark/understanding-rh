import RH.Primes.Search.WideScan
import RH.Primes.Bands.FrobAPI

/-! Only the two cut cells can lose mass. Joining adjacent runs of
cells incurs no fee at their common endpoint. -/
open Finset Real Disk.Binary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace RampWindow.Wide

lemma keep_nonneg {n : ℕ} (h : 0 < n) : 0 ≤ keep n := by
  dsimp [keep]
  have : (1:ℝ) ≤ n := by exact_mod_cast h
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using this))

private lemma cell_mass {n a b : ℕ} (hn : 0 < n) (lo : n ≤ a) (ab : a < b)
    (ok : checkCell n a b = true) :
    (keep n)^2 * (log b - log a) ≤ ∑ p ∈ block a b, dLog p := by
  have bp := Nat.cast_pos (α:=ℝ) |>.mpr (hn.trans_le (lo.trans ab.le))
  have p := (checkCell_iff hn (hn.trans_le lo) (hn.trans_le (lo.trans ab.le))).mp ok
  apply (mul_le_mul_iff_left₀ bp).mp
  rw [sq,mul_assoc,mul_assoc]
  rw [mul_assoc] at p
  refine le_trans (mul_le_mul_of_nonneg_left p (keep_nonneg hn)) ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨a₁,a₂⟩ := mem_block.mp hq
  have qp : 0 < (q.val:ℝ) := Nat.cast_pos.mpr q.prop.pos
  have lep : keep n ≤ 1-1/(q.val:ℝ) :=
    sub_le_sub_left (one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by exact_mod_cast lo.trans a₁.le)) _
  apply le_trans (mul_le_mul_of_nonneg_right lep (log_natCast_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a₂) (dLog_pos q).le)
  exact le_of_eq (by rw [dLog]; field_simp)

private noncomputable def edge (W : ℕ) (x y : ℝ) : ℝ :=
  if x < y then 1/(W:ℝ) else 0

private def Span (n W a b : ℕ) : Prop :=
  a ≤ b ∧ ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
    (keep n)^2 * (log v-log u) ≤ (∑ p ∈ between u v, dLog p) + edge W a u + edge W v b

variable {n W a b c : ℕ}

private lemma edge_mono {x y z w : ℝ} (lo : z ≤ x) (hi : y ≤ w) :
    edge W x y ≤ edge W z w := by
  unfold edge
  split
  · rw [ite_eq_left (lo.trans_lt (by assumption : x < y) |>.trans_le hi)]
  · split <;> positivity

private lemma Span.join (h : Span n W a b) (k : Span n W b c) :
    Span n W a c := by
  refine ⟨h.1.trans k.1,fun u v hu lt hv => ?_⟩
  rcases le_or_gt v (b:ℝ) with l|l
  · exact (h.2 _ _ hu lt l).trans (add_le_add le_rfl (edge_mono le_rfl (Nat.cast_le.mpr k.1)))
  rcases le_or_gt (b:ℝ) u with r|r
  · exact (k.2 _ _ r lt hv).trans
      (add_le_add (add_le_add le_rfl (edge_mono (Nat.cast_le.mpr h.1) le_rfl)) le_rfl)
  have equal : between u v = between u b ∪ between b v := by
    ext p
    rw [mem_union,mem_between,mem_between,mem_between]
    constructor
    · exact fun hit => (le_or_gt (p.val:ℝ) b).imp (And.intro hit.1) (fun a => ⟨a,hit.2⟩)
    · exact Or.rec (fun a => ⟨a.1,a.2.trans l.le⟩) (fun a => ⟨r.trans a.1,a.2⟩)
  have sep : Disjoint (between u b) (between b v) :=
    disjoint_left.mpr fun _ one two => (mem_between.mp two).1.not_ge (mem_between.mp one).2
  have x := h.2 _ _ hu r le_rfl
  have y := k.2 _ _ le_rfl l hv
  have z : edge W b b = 0 := ite_eq_right (lt_irrefl _)
  rw [z] at x y
  rw [equal,sum_union sep]
  linarith only [x,y]

private lemma run {f : ℕ → ℕ} {r : ℕ} (all : ∀ i < r, Span n W (f i) (f (i+1))) :
    Span n W (f 0) (f r) := by
  induction r with
  | zero => exact ⟨le_rfl,fun _ _ h l k => False.elim (l.not_ge (k.trans h))⟩
  | succ r ih => exact (ih (fun i hi => all i (Nat.lt_succ_of_lt hi))).join (all r (Nat.lt_succ_self _))

private lemma single {d i : ℕ} (hn : 0 < n) (hw : n ≤ W) (hd : 0 < d)
    (ok : checkCell n (d*(W+i)) (d*(W+i+1)) = true) :
    Span n W (d*(W+i)) (d*(W+i+1)) := by
  let a := d*(W+i)
  let b := d*(W+i+1)
  have ab : a < b := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hd
  have low : W ≤ a := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ hd)
  refine ⟨ab.le,fun u v hu uv hv => ?_⟩
  have wp : 0 < (W:ℝ) := Nat.cast_pos.mpr (hn.trans_le hw)
  have ap := wp.trans_le (Nat.cast_le.mpr low)
  have up := ap.trans_le hu
  have part : (keep n)^2 * (log v-log u) ≤ 1/(W:ℝ) := by
    have top : keep n ≤ 1 := sub_le_self _ (by positivity)
    have q := mul_le_mul top top (keep_nonneg hn) zero_le_one
    refine le_trans (mul_le_of_le_one_left (sub_nonneg.mpr (log_le_log up uv.le))
      (by simpa [sq] using q)) ?_
    rw [← log_div (up.trans uv).ne' up.ne']
    refine (log_le_sub_one_of_pos (div_pos (up.trans uv) up)).trans ?_
    apply le_trans _ (one_div_le_one_div_of_le wp (Nat.cast_le.mpr (Nat.le_add_right W i)))
    have base : 0 < (↑(W+i):ℝ) := wp.trans_le (Nat.cast_le.mpr (Nat.le_add_right ..))
    rw [sub_le_iff_le_add]
    apply le_trans (div_le_div₀ ((up.trans uv).le.trans hv) hv ap hu)
    dsimp [a] at *
    push_cast
    have : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    field_simp
    exact le_of_eq (by ring)
  have total : 0 ≤ ∑ p ∈ between u v, dLog p := sum_nonneg fun p _ => (dLog_pos p).le
  have nonneg (x y) : 0 ≤ edge W x y := by unfold edge; split <;> positivity
  rcases hu.eq_or_lt with rfl|hl
  · rcases hv.eq_or_lt with rfl|hr
    · have same : between a b = block a b := by ext p; simp [mem_between,mem_block]
      change _ ≤ (∑ p ∈ between a b, dLog p) + edge W a a + edge W b b
      rw [same]
      exact (cell_mass hn (hw.trans low) ab ok).trans ((le_add_of_nonneg_right (nonneg _ _)).trans
        (le_add_of_nonneg_right (nonneg _ _)))
    · rw [show edge W v b = 1/(W:ℝ) from ite_eq_left hr]
      exact part.trans (le_add_of_nonneg_left (add_nonneg total (nonneg _ _)))
  · rw [show edge W a u = 1/(W:ℝ) from ite_eq_left hl]
    exact part.trans ((le_add_of_nonneg_left total).trans (le_add_of_nonneg_right (nonneg _ _)))

private lemma doubling {d : ℕ} (hn : 0 < n) (hw : n ≤ W) (hd : 0 < d)
    (ok : ∀ j < W, checkCell n (d*(W+j)) (d*(W+j+1)) = true) :
    Span n W (d*W) (d*2*W) := by
  have r := run (n:=n) (W:=W) (r:=W) (f:=fun j => d*(W+j))
    (fun j hj => single hn hw hd (ok j hj))
  simpa only [Nat.add_zero,← two_mul,mul_assoc] using r

theorem sound {J t H : ℕ} (ok : test J t H = true) : Passed J t H := by
  have cells := test_iff.mp ok
  have d := unit_pos J t H
  have enough : m J t ≤ M J t := (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (M_large ..)
  have h : Span (m J t) (M J t) (left J t H) (right J t H) := by
    have walk := run (n:=m J t) (W:=M J t) (r:=depth J t)
      (f:=fun i => unit J t H * 2^i * M J t) (by
        intro i hi
        rw [pow_succ,←mul_assoc]
        exact doubling (m_pos ..) enough (Nat.mul_pos d (by positivity)) (cells i hi))
    simpa only [pow_zero,mul_one,mul_right_comm (unit J t H) (2^depth J t) (M J t),right,left] using walk
  intro x y hx xy hy
  have e (a b : ℝ) : edge (M J t) a b ≤ 1/(M J t:ℝ) := by
    unfold edge; split
    · exact le_rfl
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have bound := h.2 x y hx xy hy
  rw [show 2/(M J t:ℝ) = 1/M J t + 1/M J t by ring,sub_le_iff_le_add,←add_assoc]
  exact bound.trans (add_le_add (add_le_add le_rfl (e _ _)) (e _ _))

end RampWindow.Wide
