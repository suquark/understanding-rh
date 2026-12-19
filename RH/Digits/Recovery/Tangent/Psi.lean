module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Tangent.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# A curved PL profile

We approximate the quadratic `(1 - 3 q η)t + η t²` on `[1,q]` using a finite
maximum of its tangents, as a variant of chord interpolation in t:sat.
This gives the same curvature gap (tangent-line version of t:chordgap).
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

/-- Closed left endpoints spaced by w₀/2. No compactness or selected subcover. -/
private def stepSize : ℝ := p.w0 / 2

private theorem step_pos : 0 < p.stepSize := half_pos p.w0_pos

private def index (t : ℝ) := ⌊(t - 1) / p.stepSize⌋₊

private def node (j : ℕ) := 1 + j * p.stepSize

private def samples : Finset ℝ := by
  classical
  exact (Finset.range (p.index q + 1)).image p.node

private theorem samples_sub {a : ℝ} (ha : a ∈ p.samples) : a ∈ Set.Icc 1 (q : ℝ) := by
  classical
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  have hj' : j ≤ p.index q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast le_trans (by decide) p.q_ge
  have hd := p.step_pos
  have h : (j : ℝ) ≤ (q - 1 : ℝ) / p.stepSize :=
    (Nat.cast_le.mpr hj').trans (Nat.floor_le (by positivity))
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  unfold node
  linarith [(le_div_iff₀ hd).mp h]

private theorem samples_cover {t : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) :
    ∃ a ∈ p.samples, |t - a| < p.w0 / 2 := by
  classical
  have hd := p.step_pos
  have hi : p.index t ≤ p.index q := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right ht.2 _) hd.le)
  refine ⟨p.node (p.index t),Finset.mem_image_of_mem _
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)),?_⟩
  have lo : (p.index t : ℝ) ≤ (t - 1) / p.stepSize :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hd.le)
  have hi' : (t - 1) / p.stepSize < (p.index t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  change |t - (1 + (p.index t : ℝ) * p.stepSize)| < p.stepSize
  rw [abs_lt]
  constructor <;> linarith [(le_div_iff₀ hd).mp lo, (div_lt_iff₀ hd).mp hi']

private theorem samples_nonempty : p.samples.Nonempty := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast le_trans (by decide) p.q_ge
  obtain ⟨a, ha, -⟩ := p.samples_cover ⟨le_rfl, hq⟩
  exact ⟨a, ha⟩

private def slopeAt (a : ℝ) := 1 - 3 * q * p.eta + 2 * p.eta * a

private def intercept (a : ℝ) := -(p.eta * a ^ 2)

private def line (a t : ℝ) := p.slopeAt a * t + p.intercept a

private theorem line_formula (a t : ℝ) :
    p.line a t = (1 - 3 * q * p.eta) * t + p.eta * (t ^ 2 - (t - a) ^ 2) := by
  unfold line slopeAt intercept
  ring

/-- Nearest index on the bounded grid. Ties round up, negative indices to zero. -/
private def nearest (t : ℝ) :=
  min (p.index q) ⌊(t-1)/p.stepSize + 1/2⌋₊

private theorem closest (t : ℝ) (j : ℕ) (hj : j ≤ p.index q) :
    |t - p.node (p.nearest t)| ≤ |t - p.node j| := by
  let n := p.nearest t
  let z := (t-1)/p.stepSize + 1/2
  have hd := p.step_pos
  change |t - p.node n| ≤ _
  rcases lt_trichotomy j n with lt|eq|gt
  · have hp : 0 < ⌊z⌋₊ := lt_of_lt_of_le (Nat.zero_lt_of_lt lt) (min_le_right _ _)
    have hh : (n:ℝ) ≤ z := (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (Nat.floor_pos.mp hp |>.trans' zero_le_one))
    have hlo : ((n:ℝ) - 1/2) * p.stepSize ≤ t-1 :=
      (le_div_iff₀ hd).mp (by unfold z at hh; linarith)
    have gap : (j:ℝ)+1 ≤ n := by exact_mod_cast lt
    have step := mul_le_mul_of_nonneg_right gap hd.le
    apply abs_le.mpr
    unfold node
    constructor <;> linarith [le_abs_self (t - (1 + j*p.stepSize))]
  · rw [eq]
  · have hclip : ⌊z⌋₊ = n := by
      have : n = min (p.index q) ⌊z⌋₊ := rfl
      omega
    have hh : z < (n:ℝ)+1 := hclip ▸ Nat.lt_floor_add_one z
    have hhi : t-1 < ((n:ℝ)+1/2) * p.stepSize :=
      (div_lt_iff₀ hd).mp (by unfold z at hh; linarith)
    have gap : (n:ℝ)+1 ≤ j := by exact_mod_cast gt
    have step := mul_le_mul_of_nonneg_right gap hd.le
    apply abs_le.mpr
    unfold node
    constructor <;> linarith [neg_le_abs (t - (1 + j*p.stepSize))]

/-- One rounded index suffices to evaluate the profile. -/
public def psi (t : ℝ) := p.line (p.node (p.nearest t)) t

private theorem active (t : ℝ) : ∃ a ∈ p.samples, p.psi t = p.line a t := by
  classical
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (min_le_left (p.index q) ⌊(t-1)/p.stepSize + 1/2⌋₊))),rfl⟩

private theorem line_le {a : ℝ} (ha : a ∈ p.samples) (t : ℝ) : p.line a t ≤ p.psi t := by
  classical
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  have h := sq_le_sq.mpr (p.closest t j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [psi,line_formula,line_formula]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) p.eta_pos.le)

/-- Recover the finite maximum representation for the PL construction. -/
public theorem psi_isMax :
    ∃ (s : Finset ℝ) (h : s.Nonempty) (a b : ℝ → ℝ),
      ∀ t, p.psi t = s.sup' h (fun i => a i * t + b i) := by
  refine ⟨p.samples,p.samples_nonempty,p.slopeAt,p.intercept,fun t => le_antisymm ?_ ?_⟩
  · obtain ⟨a,ha,he⟩ := p.active t
    rw [he]
    exact Finset.le_sup' (fun i => p.line i t) ha
  · exact Finset.sup'_le _ _ (fun i hi => p.line_le hi t)

private theorem slope_base_nonneg : 0 ≤ 1 - 3 * q * p.eta := by
  apply sub_nonneg.mpr
  have hB := p.B_pos
  unfold eta
  field_simp
  nlinarith [p.B_ge, p.q_bound]

private theorem w0_small : p.w0 ≤ p.eta ∧ p.w0 ≤ 1 := by
  have hB : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  exact ⟨inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hB (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ hB)⟩

private theorem slope_mem {a : ℝ} (ha : a ∈ p.samples) :
    p.slopeAt a ∈ Set.Icc 0 1 := by
  obtain ⟨ha0, haq⟩ := p.samples_sub ha
  unfold slopeAt
  constructor
  · exact add_nonneg p.slope_base_nonneg (by have := p.eta_pos; positivity)
  · have hη := p.eta_pos
    have h : 2 * a ≤ 3 * q := by linarith
    linear_combination p.eta * h

private theorem intercept_nonpos (a : ℝ) : p.intercept a ≤ 0 := by
  have hη := p.eta_pos
  exact neg_nonpos.mpr (by positivity)

public theorem psi_upper {t : ℝ} (ht : 0 ≤ t) : p.psi t ≤ t := by
  obtain ⟨a, ha, eq⟩ := p.active t
  rw [eq]
  unfold line
  linear_combination t * (p.slope_mem ha).2 + p.intercept_nonpos a

public theorem psi_lower {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (1 - 3 * q * p.eta) * t ≤ p.psi t := by
  obtain ⟨a, ha, hd⟩ := p.samples_cover ⟨ht, htq⟩
  apply le_trans _ (p.line_le ha t)
  rw [p.line_formula]
  apply le_add_of_nonneg_right
  apply mul_nonneg p.eta_pos.le
  apply sub_nonneg.mpr
  exact sq_le_sq.mpr (le_trans (by linarith [p.w0_small.2]) (le_abs_self t))

public theorem psi_nonneg {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) : 0 ≤ p.psi t :=
  le_trans (mul_nonneg p.slope_base_nonneg (by positivity)) (p.psi_lower ht htq)

/-- A single supporting line is enough for the product. -/
public theorem psi_winner (t : ℝ) :
    ∃ a b : ℝ, p.psi t = a*t+b ∧ ∀ u, a*u+b ≤ p.psi u := by
  obtain ⟨j,hj,he⟩ := p.active t
  exact ⟨p.slopeAt j,p.intercept j,he,p.line_le hj⟩

public theorem psi_lipschitz : LipschitzWith 1 p.psi := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have aux (x y : ℝ) : p.psi x - p.psi y ≤ |x - y| := by
    obtain ⟨a, ha, eq⟩ := p.active x
    rw [eq]
    calc
      _ ≤ p.line a x - p.line a y := sub_le_sub_left (p.line_le ha _) _
      _ = p.slopeAt a * (x - y) := by unfold line; ring
      _ ≤ 1 * |x - y| := (mul_le_mul_of_nonneg_left
        (le_abs_self _) (p.slope_mem ha).1).trans
        (mul_le_mul_of_nonneg_right (p.slope_mem ha).2 (abs_nonneg _))
      _ = _ := one_mul _
  exact abs_le.mpr ⟨by linarith [aux y x, abs_sub_comm x y], aux x y⟩

-- Curvature gap. The nearest sample improves the value by more than ζ.
private theorem zeta_budget :
    p.zeta ≤ p.eta * (p.w0 ^ 2 - (p.w0 / 2) ^ 2) := by
  have hB := p.B_pos
  unfold zeta eta w0
  field_simp
  have : (2 : ℝ) ≤ p.B ^ 8 := by
    have h := p.B_ge
    exact le_trans (by linarith : (2 : ℝ) ≤ p.B)
      (le_self_pow₀ (by linarith) (by decide))
  linarith

private theorem gap {t a : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) (hd : p.w0 ≤ |t - a|) :
    p.line a t + p.zeta ≤ p.psi t := by
  obtain ⟨b, hb, hd'⟩ := p.samples_cover ht
  apply le_trans _ (p.line_le hb t)
  rw [line_formula, line_formula]
  have hη := p.eta_pos
  have h₁ := sq_le_sq.mpr (le_trans hd'.le (le_abs_self _))
  have h₂ := sq_le_sq.mpr (le_trans (abs_of_pos p.w0_pos).le hd)
  linear_combination p.zeta_budget + p.eta * h₁ + p.eta * h₂

public theorem psi_cover : TangentCover p p.psi := by
  classical
  let s := p.samples.filter (· ∈ Set.Icc (1 + p.eta) (q - p.eta))
  let tan (a : s) : Tangent p p.psi :=
    have ha := (Finset.mem_filter.mp a.property).1
    { A := p.slopeAt a
      C := p.intercept a
      t0 := a
      t0_mem := (Finset.mem_filter.mp a.property).2
      A_mem := p.slope_mem ha
      C_nonpos := p.intercept_nonpos _
      support := fun t _ => p.line_le ha t
      gap := fun _ ht hd => p.gap ht hd }
  refine ⟨fun t ht => le_trans (p.psi_upper (by linarith [ht.1])) ht.2,
    s.attach.image tan, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a, ha, eq⟩ := p.active t
  have hη := p.eta_pos
  have hd : |t - a| < p.w0 := by
    by_contra! h
    have ht : t ∈ Set.Icc 1 (q : ℝ) := ⟨by linarith, by linarith⟩
    linarith [p.gap ht h, p.zeta_pos]
  have has : a ∈ s := by
    obtain ⟨_, _⟩ := abs_lt.mp (hd.trans_le p.w0_small.1)
    exact Finset.mem_filter.mpr ⟨ha, by constructor <;> linarith⟩
  exact ⟨tan ⟨a, has⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), eq.symm⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
