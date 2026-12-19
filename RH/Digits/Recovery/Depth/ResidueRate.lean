module
public import RH.Digits.Recovery.Geometry.Wall
public import RH.Digits.Labels.ResidueSplit
import RH.Tactics.Pulse

/-! At depth h (at most 3k) and degree d we claim horizontal rate
(2k - h/4) / d. Half of the one-step loss allows tilting to a pair
of rates meeting at the left endpoint of a retained bin. The other
half covers the width of that bin. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
open OAI.NumberTheory.Transcendence.Tensor Params
variable {q d h : ℕ} {p : Params q}

def top (p : Params q) (h : ℕ) := 2 * (p.k : ℝ) - h / 4

def span (p : Params q) (d h : ℕ) (P : Plane) :=
  max (top p h / d * P 0) 0

theorem closed (p : Params q) (d h : ℕ) : View.Knows.OnCell (span p d h) := by
  refine ⟨Cell.seg !₂[top p h/d,0],funext fun P => ?_⟩
  simp [span,Cell.support_seg,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem top_ge (hh : h ≤ 3*p.k) : (p.k : ℝ) ≤ top p h := by
  have a : (h : ℝ) ≤ 3*p.k := by exact_mod_cast hh
  unfold top
  linarith [Nat.cast_nonneg (α:=ℝ) p.k]

theorem top_le (p : Params q) (h : ℕ) : top p h ≤ 2*p.k :=
  sub_le_self _ (by positivity)

theorem slope_le (p : Params q) (h d : ℕ) (hd : 0 < d) : top p h / d ≤ 2*p.k :=
  (div_le_iff₀ (by positivity)).mpr ((top_le p h).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)))

theorem next (p : Params q) (h : ℕ) : top p (h+1) = top p h - 1/4 := by
  simp only [top,Nat.cast_add,Nat.cast_one]
  ring

theorem antitone (p : Params q) (d : ℕ) {h' : ℕ} (hh : h ≤ h') (hh' : h' ≤ 3*p.k) (P : Plane) :
    span p d h' P ≤ span p d h P := by
  by_cases hp : 0 ≤ P 0
  · refine max_le_max (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) (by positivity)) hp) le_rfl
    gcongr
  · have nn := (Nat.cast_nonneg (α := ℝ) p.k).trans (top_ge hh')
    exact max_le ((mul_nonpos_of_nonneg_of_nonpos (div_nonneg nn (by positivity))
      (le_of_not_ge hp)).trans (le_max_right ..)) (le_max_right ..)

def tilt (p : Params q) (h d : ℕ) (s : ℝ) :=
  (top p h - 1/8) / ((d+1 : ℕ) * s)

section
variable {x y w : p.Bin}
    (r : x.Retain y w (d+1)) (hd : 0 < d)
    (hk : d+1 ≤ p.k) (hh : h+1 ≤ 3*p.k)

private lemma margin : 4 * (p.k:ℝ) * (2 * p.k * p.chi) ≤ 1/8 := by
  pulse_bound p

include r hd hk

private theorem distance {a b c : ℝ}
    (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    |((d + 1 : ℕ) : ℝ) * ((b-c)/(b-a)) - 1| ≤ 2 * p.k * p.chi ∧
    |((d + 1 : ℕ) : ℝ) * ((c-a)/(b-a)) - d| ≤ 2 * p.k * p.chi := by
  have nd : (0:ℝ) < (d+1 : ℕ) := by positivity
  have dx : ((d+1 : ℕ) : ℝ) ≤ p.k := by exact_mod_cast hk
  have h1 : |((d+1 : ℕ):ℝ) * ((b-c)/(b-a)) - 1| ≤ 2 * p.k * p.chi := by
    have u := mul_le_mul_of_nonneg_left (r.stable ha hb hc) nd.le
    rw [← abs_of_pos nd,← abs_mul,abs_of_pos nd,mul_sub,mul_one_div_cancel nd.ne'] at u
    exact u.trans (by have := p.chi_pos; nlinarith only [mul_le_mul_of_nonneg_right dx this.le])
  have gap : 0 < b-a := p.g_pos.trans_le (Bin.gap r.1 r.2.1 ha hb)
  refine ⟨h1,?_⟩
  rw [show ((d+1:ℕ):ℝ) * ((c-a)/(b-a)) - d = -(((d+1:ℕ):ℝ) * ((b-c)/(b-a)) - 1)
    by push_cast; field_simp; ring,abs_neg]
  exact h1

private theorem locate {a b c : ℝ}
    (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    p.g/2 ≤ (d+1:ℕ) * (b-c) ∧ p.g/2 ≤ (d+1:ℕ) * (c-a) := by
  have gap := Bin.gap r.1 r.2.1 ha hb
  have pos := p.g_pos.trans_le gap
  have tiny : 2 * (p.k:ℝ) * p.chi ≤ 1/2 := by pulse_bound p
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨l,u⟩ := distance r hd hk ha hb hc
  rw [← mul_div_assoc] at l u
  constructor
  · exact (div_le_div_of_nonneg_right gap (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [div_le_iff₀ (by norm_num)]; linarith only
        [(le_div_iff₀ pos).mp (show 1/2 ≤ ((d+1:ℕ):ℝ)*(b-c)/(b-a) by linarith [(abs_le.mp l).1])])
  · exact (div_le_div_of_nonneg_right gap (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [div_le_iff₀ (by norm_num)]; linarith only
        [(le_div_iff₀ pos).mp (show 1/2 ≤ ((d+1:ℕ):ℝ)*(c-a)/(b-a) by linarith [(abs_le.mp u).1])])

omit r hd hk in
theorem beta_pos (hh : h+1 ≤ 3*p.k) : 0 < top p h - 1/8 := by
  have k1 : (1:ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  linarith only [k1, top_ge (Nat.le_of_succ_le hh)]

include hh

omit r hd hk in
private theorem toll {R t : ℝ} (ht : 1 ≤ t) (hr : |R-t| ≤ 2*p.k*p.chi) :
    (top p h-1/8)*t ≤ top p h * R := by
  have ae := mul_le_mul_of_nonneg_left (abs_le.mp hr).1
    ((Nat.cast_nonneg (α:=ℝ) p.k).trans (top_ge (Nat.le_of_succ_le hh)))
  have e := mul_le_mul_of_nonneg_right (top_le p h)
    (show 0 ≤ 2*(p.k:ℝ)*p.chi by have := p.chi_pos; positivity)
  linarith only [e,margin (p:=p),ht,ae]

theorem control {a b c : ℝ} (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    tilt p h d (b-c) * (b-a) ≤ top p h ∧
    tilt p h d (c-a) * (b-a) ≤ top p h / d := by
  have gap := p.g_pos.trans_le (Bin.gap r.1 r.2.1 ha hb)
  obtain ⟨u,v⟩ := distance r hd hk ha hb hc
  obtain ⟨j,k⟩ := locate r hd hk ha hb hc
  have h0 := half_pos p.g_pos
  have e := h0.trans_le j
  have e' := h0.trans_le k
  have s := toll hh (by norm_num) u
  have t := toll hh (by exact_mod_cast hd) v
  rw [mul_one,← mul_div_assoc,← mul_div_assoc] at s
  rw [← mul_div_assoc,← mul_div_assoc] at t
  constructor
  · rw [tilt, div_mul_eq_mul_div,div_le_iff₀ e]
    linarith only [(le_div_iff₀ gap).mp s]
  · rw [tilt, div_mul_eq_mul_div,div_le_div_iff₀ e' (by positivity)]
    linarith only [(le_div_iff₀ gap).mp t]

theorem output {a b c l : ℝ} (ha : a ∈ x.I) (hb : b ∈ y.I)
    (hc : c ∈ w.I) (hl : l ∈ w.I) :
    top p (h+1) / (d+1:ℕ) ≤ tilt p h d (b-l)*(b-c) := by
  have gap := p.g_pos.trans_le (Bin.gap r.1 r.2.1 ha hb)
  have lj := (half_pos p.g_pos).trans_le (locate r hd hk ha hb hl).1
  let A := top p (h+1)
  let B := top p h - 1/8
  have u := mul_le_mul_of_nonneg_left (abs_le.mp (distance r hd hk ha hb hc).1).1
    (beta_pos hh).le
  have v := mul_le_mul_of_nonneg_left (abs_le.mp (distance r hd hk ha hb hl).1).2
    ((Nat.cast_nonneg (α:=ℝ) p.k).trans (top_ge hh))
  have z := mul_le_mul_of_nonneg_right
    (show A+B ≤ 4*p.k by unfold A B; linarith only [top_le p h,top_le p (h+1)])
    (show 0 ≤ 2*(p.k:ℝ)*p.chi by have := p.chi_pos; positivity)
  unfold A B at z
  have comp : top p (h+1) * ((d+1:ℕ) * ((b-l)/(b-a))) ≤
      (top p h - 1/8) * ((d+1:ℕ) * ((b-c)/(b-a))) := by
    linarith only [u,v,z,margin (p:=p),next p h]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff_of_pos_right gap] at comp
  rw [tilt, div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) lj]
  linarith only [comp]

theorem allowances {a b c : ℝ} (ha : a ∈ x.I) (hb : b ∈ y.I)
    (hc : c ∈ w.I) :
    0 < tilt p h d (b-c) ∧ tilt p h d (b-c) ≤ 4*p.k/p.g ∧
    0 < tilt p h d (c-a) ∧ tilt p h d (c-a) ≤ 4*p.k/p.g := by
  have good (s : ℝ) (hs : p.g/2 ≤ (d+1:ℕ) * s) :
      0 < tilt p h d s ∧ tilt p h d s ≤ 4*p.k/p.g := by
    have pos := (half_pos p.g_pos).trans_le hs
    refine ⟨div_pos (beta_pos hh) pos, ?_⟩
    calc
      _ ≤ (2*p.k) / (p.g/2) := div_le_div₀ (by positivity)
        ((sub_le_self _ (by norm_num)).trans (top_le p h))
        (half_pos p.g_pos) hs
      _ = _ := by ring
  obtain ⟨j,k⟩ := locate r hd hk ha hb hc
  obtain ⟨l,u⟩ := good _ j
  exact ⟨l,u,good _ k⟩

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
