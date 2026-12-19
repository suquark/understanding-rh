module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Geometry.Choose

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/-- Grid of time cuts including both boundaries of the output sector. -/
structure Grid (c : Frame p) where
  n : ℕ
  size : (n : ℝ) + 3 ≤ Real.exp ((p.B : ℝ) ^ 4)
  cut : Fin (n + 1) → ℝ
  mono : Monotone cut
  first : cut 0 = L p
  last : cut (Fin.last _) = H p
  track (i : Fin n) : L p + ((i.val - 2 : ℕ) : ℝ) * δ p ≤ cut i.castSucc ∧
    cut i.succ ≤ L p + ((i.val - 2 : ℕ) : ℝ) * δ p + 5 * δ p
  a : ℕ
  d : ℕ
  ha : a < n+1
  hd : d+2 < n+1
  open_eq : cut ⟨a,ha⟩ = c.openTime
  close_eq : cut ⟨d+2,hd⟩ = c.closeTime

/-- The count uses only a lower bound on B and m ≤ exp B. -/
lemma grid_count (B m : ℕ) (hb : 16005 ≤ B) (hm : (m : ℝ) ≤ Real.exp B) :
    16000 * (m : ℝ) * B + 5 ≤ Real.exp ((B : ℝ)^4) := by
  have h : 16005 ≤ (B : ℝ) := by exact_mod_cast hb
  have h' : (B : ℝ) ≤ Real.exp B := by linarith [Real.add_one_le_exp (B : ℝ)]
  have h1 : 1 ≤ (B : ℝ) := by linarith
  have h2 : 16005 ≤ Real.exp B := h.trans h'
  calc
    _ ≤ 16000 * Real.exp B * Real.exp B + 5 := by gcongr
    _ ≤ 16005 * Real.exp B ^ 2 := by nlinarith
    _ ≤ Real.exp B * Real.exp B ^ 2 := by gcongr
    _ = Real.exp ((B : ℝ) + (B+B)) := by rw [Real.exp_add,Real.exp_add,sq]
    _ ≤ _ := Real.exp_le_exp.mpr (le_trans (show _ ≤ (B : ℝ)^2 by nlinarith)
      (pow_le_pow_right₀ h1 (by decide)))

/-- Use only the cells indexed by the rational approximations. -/
def Frame.gridOf (c : Frame p) {a d : ℕ} (h : Located c a d) : Grid c := by
  refine ⟨4000*p.k, ?_, fun i ↦ located c a d i.val, ?_, h.zero, h.last,
    fun i => h.track i.val, a, d, ?_, ?_, Located.open_eq, h.close⟩
  · have h' := grid_count p.B p.m (by have := p.q_lower; have := p.B_lower; omega) p.m_upper
    unfold Params.k
    push_cast
    linarith only [h']
  · exact fun _ _ ht => h.mono ht
  · have := h.order; have := h.stop; omega
  · have := h.stop; omega

namespace Grid

variable {c : Frame p} (g : Grid c)

/-- Fan in clock coordinates, with the grid cuts. -/
def fan : Fan g.n where
  x := c.normal
  y := axis
  x_ne_zero := c.normal_ne
  diff_ne := c.normalLag_ne
  cut := g.cut
  mono := g.mono

/-- Indices of bins on the clock fan. -/
abbrev Bin := Fan.Bin g.n

lemma card_le : (Fintype.card g.Bin : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) := by
  simpa [Bin] using g.size

/-- Use a fixed rational time for each finite bin, even when its endpoints
coincide. The tails retain their original times. -/
def time : g.Bin → ℝ
  | .back | .low => L p
  | .mid i => L p + ((i.val - 2 : ℕ) : ℝ) * δ p
  | .high => H p

lemma time_bounds (i : g.Bin) : L p ≤ g.time i ∧ g.time i ≤ H p := by
  have h : L p ≤ H p := by linarith only [rates p]
  cases i with
  | mid i =>
    change L p ≤ L p + ((i.val - 2 : ℕ) : ℝ) * δ p ∧ _
    refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity)
      (by linarith only [rates p])),(g.track i).1.trans ?_⟩
    exact (g.mono (Fin.le_last _)).trans_eq g.last
  | _ => simp [time, h]

lemma span (i j : g.Bin) : g.time i - g.time j ≤ 4 / p.q := by
  have h : H p - L p = 4 / p.q := by unfold H L ρ; ring
  exact (sub_le_sub (g.time_bounds i).2 (g.time_bounds j).1).trans_eq h

/-- End bins run from a through d+1. Their status depends only on indices. -/
def IsEnd : g.Bin → Prop
  | .mid i => g.a ≤ i.val ∧ i.val < g.d+2
  | _ => False

def ends : Finset g.Bin := Finset.univ.filter fun i => output g.a g.d i

lemma mem_ends {i : g.Bin} : i ∈ g.ends ↔ g.IsEnd i := by
  cases i <;> simp [ends,output,IsEnd]

lemma end_bounds {i : Fin g.n} (h : g.IsEnd (.mid i)) :
    c.openTime ≤ g.cut i.castSucc ∧ g.cut i.succ ≤ c.closeTime := by
  rw [←g.open_eq, ←g.close_eq]
  exact ⟨g.mono h.1, g.mono h.2⟩

lemma end_time_ge {i : g.Bin} (h : i ∈ g.ends) : 1 + ρ p / 3 ≤ g.time i := by
  replace h := g.mem_ends.mp h
  cases i with
  | mid i =>
    have he := c.output_times.1.trans ((g.end_bounds h).1.trans (g.mono (Fin.castSucc_le_succ i)))
    rw [time]
    linarith only [he, (g.track i).2, rates p]
  | _ => exact h.elim

/-- Open output sector meets only closed bins assigned to that sector. -/
lemma end_of_cover {i : g.Bin} {P : Plane} (h : P ∈ g.fan.cover i)
    (hw : c.Iw.interior P) : i ∈ g.ends := by
  have he : 0 < c.ell P :=
    (mul_pos (by linarith only [rates p]) hw.1).trans_le (c.ell_output hw)
  obtain ⟨hlo, hhi⟩ := (c.interior_output_iff hw.1).mp hw
  apply g.mem_ends.mpr
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    have hs : P 0 ≤ L p * c.ell P := by
      rw [← axis_inner, ← g.first]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hs)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | high =>
    have hs : H p * c.ell P ≤ P 0 := by
      rw [← axis_inner, ← g.last]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hs.trans_lt hhi)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | mid i =>
    have hbounds : g.cut i.castSucc * c.ell P ≤ P 0 ∧ P 0 ≤ g.cut i.succ * c.ell P := by
      rw [← axis_inner]
      exact h.2
    constructor
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hbounds.2)
      rw [←g.open_eq] at hlt
      exact Nat.le_of_lt_succ (g.mono.reflect_lt hlt)
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hbounds.1.trans_lt hhi)
      rw [←g.close_eq] at hlt
      exact g.mono.reflect_lt hlt

/-- Open bins at the end lie inside the open output sector. -/
lemma end_inside {i : g.Bin} {P : Plane} (hi : i ∈ g.ends)
    (h : P ∈ g.fan.inside i) : c.Iw.interior P := by
  replace hi := g.mem_ends.mp hi
  cases i with
  | mid i =>
    have he : 0 < c.ell P := h.1
    replace hi := g.end_bounds hi
    have hb : c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
      rw [← axis_inner]
      exact ⟨(mul_le_mul_of_nonneg_right hi.1 he.le).trans_lt h.2.1,
        h.2.2.trans_le (mul_le_mul_of_nonneg_right hi.2 he.le)⟩
    refine (c.interior_output_iff ?_).mpr hb
    exact (mul_pos (by linarith only [c.output_times, rates p]) he).trans hb.1
  | _ => exact hi.elim

/-- Timestamp test on a closed bin, with the obvious exceptions for tails. -/
lemma stamp {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i) :
    (g.time i = L p ∨ g.time i * c.ell P ≤ P 0) ∧
    (g.time i = H p ∨ P 0 ≤ (g.time i + 5 * δ p) * c.ell P) := by
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    refine ⟨.inl rfl, .inr ?_⟩
    rw [← axis_inner]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    change g.cut 0 ≤ L p + _
    linarith only [g.first, rates p]
  | high =>
    refine ⟨.inr ?_, .inl rfl⟩
    rw [← axis_inner, time, ← g.last]
    exact h.2
  | mid i =>
    rw [← axis_inner]
    exact ⟨.inr ((mul_le_mul_of_nonneg_right (g.track i).1 he.le).trans h.2.1),
      .inr (h.2.2.trans (mul_le_mul_of_nonneg_right (g.track i).2 he.le))⟩

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
