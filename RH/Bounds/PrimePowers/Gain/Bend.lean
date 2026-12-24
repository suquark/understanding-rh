module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A mesh on the rising segment. The last line is maximal
at and after the crossing. A short row has its own fixed list and no correction. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/-- The last sample is the crossing. The slopes determine
which prime list can be used at the projection s. -/
structure Bend where
  I : Type
  [fin : Fintype I]
  near : I → ℝ → ℝ → Prop
  slope : I → ℝ
  intercept : I → ℝ
  main : I

attribute [instance] Bend.fin

namespace Bend

variable (b : Bend)

instance : Nonempty b.I := ⟨b.main⟩

def piece (θ : b.I → ℝ) (i : b.I) (s : ℝ) : ℝ :=
  b.slope i * s + (b.intercept i + θ i)

/-- Properties to maintain under perturbations θ. -/
structure Valid (d u ρ η : ℝ) (θ : b.I → ℝ) : Prop where
  slope_mem (i) : b.slope i ∈ Ico 0 η
  intercept_mem (i) : b.intercept i + θ i ∈ Ico 0 η
  close (i) {s} (hs : s ∈ Icc d u)
    (hmax : ∀ j, b.piece θ j s ≤ b.piece θ i s) :
    b.near i s ρ

/-- On the positive interval the logarithm changes by at most dist/d. -/
private lemma grid_log {d x y ρ : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y)
    (hr : 0 < ρ) (h : dist x y < d * ρ) :
    |Real.log x - Real.log y| ≤ ρ := by
  have half {s t : ℝ} (hs : d ≤ s) (ht : d ≤ t) (hst : dist s t < d * ρ) :
      Real.log s - Real.log t ≤ ρ := by
    have hp := hd.trans_le ht
    rw [← Real.log_div (hd.trans_le hs).ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (hd.trans_le hs) hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, one_mul]
    rw [Real.dist_eq] at hst
    nlinarith [le_abs_self (s - t)]
  exact abs_sub_le_iff.mpr ⟨half hx hy h, half hy hx (by rwa [dist_comm])⟩

/-- A finite set of sample points. Its final point is the crossing. -/
structure Mesh (N : ℕ) (d u ρ : ℝ) where
  node : Fin (N+1) → ℝ
  low (i) : d ≤ node i
  upper (i) : node i ≤ node (Fin.last N)
  distinct (i) : i ≠ Fin.last N → node i < node (Fin.last N)
  last : node (Fin.last N) ≤ u
  fill {x : ℝ} : x ∈ Icc d (node (Fin.last N)) → ∃ i, |x - node i| ≤ d*ρ/2
  right {x : ℝ} : x ∈ Icc (node (Fin.last N)) u →
    |Real.log x - Real.log (node (Fin.last N))| ≤ ρ

def rate (u η : ℝ) := η / (4*(u^2 + u + 1))

lemma rate_pos {u η : ℝ} (hu : 0 < u) (hη : 0 < η) : 0 < rate u η := by
  unfold rate
  positivity

namespace Mesh
variable {N : ℕ} {d u ρ η : ℝ} (A : Mesh N d u ρ)

def scale (N : ℕ) (u η : ℝ) := if N=0 then 0 else rate u η

abbrev grid (η : ℝ) : Bend where
  I := Fin (N+1)
  near i x r := |Real.log x - Real.log (A.node i)| ≤ r
  slope i := scale N u η * (2*A.node i)
  intercept i := scale N u η * (A.node (Fin.last N)^2 - A.node i^2)
  main := Fin.last N

theorem quadratic (θ : Fin (N+1) → ℝ) (i : Fin (N+1)) (x : ℝ) :
    (A.grid η).piece θ i x =
      scale N u η * ((x^2 + A.node (Fin.last N)^2) - (x-A.node i)^2) + θ i := by
  simp only [piece]
  ring

theorem last_slope (h : 0 < rate u η) (i : Fin (N+1)) :
    (A.grid η).slope i ≤ (A.grid η).slope (Fin.last N) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.upper i) (by norm_num))
    (by unfold scale;split;exact le_rfl;exact h.le)

/-- The unperturbed maximum selects a nearest sample. Only subsequent
prime-specific changes of the intercepts use this tolerance. -/
def room (η : ℝ) :=
  let k := rate u η
  let last := Fin.last N
  min (k * min 1 ((d*ρ)^2) / 4)
    (Finset.univ.inf' Finset.univ_nonempty (fun i =>
      if i = last then k else k * (A.node last - A.node i)^2/2))

lemma room_pos (hd : 0 < d) (hu : d < u) (hr : 0 < ρ) (hη : 0 < η) :
    0 < A.room η := by
  have h := rate_pos (hd.trans hu) hη
  refine lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr ?_)
  intro i _
  split
  · exact h
  next hi =>
    have := sub_pos.mpr (A.distinct i hi)
    positivity

theorem top (hd : 0 < d) (hu : d < u) (hη : 0 < η)
    (θ : Fin (N+1) → ℝ) (hθ : ∀ i, θ i ∈ Icc 0 (A.room η))
    {x : ℝ} (hx : A.node (Fin.last N) ≤ x) (i : Fin (N+1)) (hi : i ≠ Fin.last N) :
    (A.grid η).piece θ i x < (A.grid η).piece θ (Fin.last N) x := by
  have hn : N ≠ 0 := by rintro rfl;apply hi;apply Fin.ext;omega
  have hi' := sub_pos.mpr (A.distinct i hi)
  have k := rate_pos (hd.trans hu) hη
  have h := (hθ i).2.trans ((min_le_right ..).trans
    (Finset.inf'_le _ (Finset.mem_univ i)))
  rw [ite_eq_right hi] at h
  rw [A.quadratic,A.quadratic,scale,ite_eq_right hn]
  have le : (A.node (Fin.last N) - A.node i)^2 + (x-A.node (Fin.last N))^2 ≤ (x-A.node i)^2 := by
    nlinarith only [mul_nonneg hi'.le (sub_nonneg.mpr hx)]
  linarith only [mul_le_mul_of_nonneg_left le k.le,h,
    mul_pos k (pow_pos hi' 2),(hθ (Fin.last N)).1]

theorem valid (hd : 0 < d) (hu : d < u) (hr : 0 < ρ) (hη : 0 < η)
    (θ : Fin (N+1) → ℝ) (hθ : ∀ i, θ i ∈ Icc 0 (A.room η)) :
    (A.grid η).Valid d u ρ η θ := by
  have up := hd.trans hu
  have k := rate_pos up hη
  have sz : rate u η * (4*(u^2+u+1)) = η := div_mul_cancel₀ _ (by positivity)
  have hlow (i) := hd.trans_le (A.low i)
  have hhigh (i) := (A.upper i).trans A.last
  have ks : 0 ≤ scale N u η ∧ scale N u η ≤ rate u η := by
    unfold scale;split <;> simp [k.le]
  constructor
  · intro i
    refine ⟨mul_nonneg ks.1 (mul_pos two_pos (hlow _)).le,?_⟩
    change scale N u η * (2*A.node i) < η
    apply lt_of_le_of_lt (mul_le_mul ks.2 (mul_le_mul_of_nonneg_left (hhigh i) two_pos.le)
      (mul_pos two_pos (hlow i)).le k.le)
    linarith only [sz,k,mul_pos k up,mul_nonneg k.le (sq_nonneg u)]
  · intro i
    have hdiff := sub_nonneg.mpr (pow_le_pow_left₀ (hlow i).le (A.upper i) 2)
    refine ⟨add_nonneg (mul_nonneg ks.1 hdiff) (hθ i).1,?_⟩
    have h1 : θ i ≤ rate u η * 1 / 4 := (hθ i).2.trans
      ((min_le_left ..).trans (by gcongr; exact min_le_left ..))
    have h2 := mul_le_mul ks.2 (sub_le_self _ (sq_nonneg (A.node i)) |>.trans
        (pow_le_pow_left₀ (hlow _).le A.last 2)) hdiff k.le
    change scale N u η * (A.node (Fin.last N)^2 - A.node i^2) + θ i < η
    linarith only [sz,k,h1,h2,mul_pos k up,mul_nonneg k.le (sq_nonneg u)]
  intro i x hx win
  rcases le_total (A.node (Fin.last N)) x with h|h
  · by_cases hi : i = Fin.last N
    · subst i; exact A.right ⟨h,hx.2⟩
    exact ((A.top hd hu hη θ hθ h i hi).not_ge (win _)).elim
  obtain ⟨j,hj⟩ := A.fill ⟨hx.1,h⟩
  apply grid_log hd hx.1 (A.low i) hr
  rw [Real.dist_eq]
  by_cases hn : N=0
  · subst N; change Fin (0+1) at i; rw [show i = j by apply Fin.ext; omega]; exact hj.trans_lt (half_lt_self (mul_pos hd hr))
  have cmp := win j
  rw [A.quadratic,A.quadratic,scale,ite_eq_right hn] at cmp
  have near : (x-A.node j)^2 ≤ (d*ρ/2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
  have rr : θ i ≤ rate u η * (d*ρ)^2/4 := (hθ i).2.trans
    ((min_le_left ..).trans (by gcongr; exact min_le_right ..))
  by_contra! no
  have far : (d*ρ)^2 ≤ (x-A.node i)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (mul_pos hd hr).le no 2
  linarith only [cmp,rr,(hθ j).1,mul_le_mul_of_nonneg_left near k.le,
    mul_le_mul_of_nonneg_left far k.le,mul_pos k (pow_pos (mul_pos hd hr) 2)]

end Mesh

/-- Actual bend value. -/
def value (θ : b.I → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b.piece θ i s

lemma piece_le_value (θ) (i) (s) : b.piece θ i s ≤ b.value θ s :=
  Finset.le_sup' (fun j => b.piece θ j s) (Finset.mem_univ i)

lemma exists_active (θ) (s) : ∃ i, b.value θ s = b.piece θ i s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b.piece θ i s)
  exact ⟨i, hi⟩

variable {b} {θ : b.I → ℝ}

lemma Valid.value_mem {d u ρ η s : ℝ} (h : b.Valid d u ρ η θ) (hs : 0 ≤ s) :
    b.value θ s ∈ Ico 0 (η * (s + 1)) := by
  obtain ⟨i, hi⟩ := b.exists_active θ s
  rw [hi, mul_add, mul_one]
  exact ⟨add_nonneg (mul_nonneg (h.slope_mem i).1 hs) (h.intercept_mem i).1,
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (h.slope_mem i).2.le hs)
      (h.intercept_mem i).2⟩

end Bend

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
