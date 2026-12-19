module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! One affine function per grid point. The difference of two successive
functions reads the signed distance from the later grid point. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/-- Finite family of affine functions used to bend a clause. The `main` one is intended to have
highest intercept. -/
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
  slope_mem (i) : b.slope i ∈ Ioo 0 η
  intercept_mem (i) : b.intercept i + θ i ∈ Ioo 0 η
  top (i) (hi : i ≠ b.main) :
    b.intercept i + θ i < b.intercept b.main + θ b.main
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

/-- A prescribed number N+1 of equal gaps gives both endpoints and N interior points. -/
def node (d u : ℝ) (N : ℕ) (i : Fin (N+2)) : ℝ :=
  d + (i.val:ℝ) * ((u-d)/(N+1:ℝ))

lemma node_mem {d u : ℝ} (hu : d < u) (N : ℕ) (i : Fin (N+2)) : node d u N i ∈ Icc d u := by
  have hp : 0 < (N+1 : ℝ) := by positivity
  have hw := div_pos (sub_pos.mpr hu) hp
  have hi : (i.val:ℝ) ≤ N+1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have step := mul_le_mul_of_nonneg_right hi hw.le
  rw [mul_div_cancel₀ _ hp.ne'] at step
  unfold node
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

variable {N : ℕ}

/-- The first i+1 increments s - node j have sum
    (i+1) * s - offset i. The nodes form an arithmetic progression. -/
def offset (d u : ℝ) (i : Fin (N+2)) : ℝ :=
  (i.val + 1 : ℝ) * ((d + node d u N i)/2)

def rate (N : ℕ) (u η : ℝ) := η / (4*((N:ℝ)+3)*(u+1))

def grid (N : ℕ) (d u η : ℝ) : Bend where
  I := Fin (N+2)
  near i s ρ := |Real.log s - Real.log (node d u N i)| ≤ ρ
  slope i := rate N u η * (i.val + 1 : ℝ)
  intercept i := η/2 - rate N u η * offset d u i
  main := 0

def room (N : ℕ) (d u η : ℝ) : ℝ :=
  let κ := rate N u η
  min η (min (κ*d) (κ*((u-d)/(N+1:ℝ))))

lemma room_pos (N : ℕ) {d u η : ℝ} (hd : 0 < d) (hu : d < u) (hη : 0 < η) :
    0 < room N d u η := by
  have := sub_pos.mpr hu
  have := hd.trans hu
  unfold room rate
  dsimp
  positivity

/-- A winning line only needs to be compared with its two neighbours. -/
private lemma close_node (N : ℕ) {d u ρ η s : ℝ} (hd : 0 < d) (hu : d < u)
    (hρ : 0 < ρ) (fine : (u-d)/(N+1:ℝ) < d*ρ/2) (hs : s ∈ Icc d u)
    (θ : Fin (N+2) → ℝ) (hk : 0 < rate N u η)
    (diff : ∀ i j, θ i - θ j < rate N u η *((u-d)/(N+1:ℝ))/4)
    (i : Fin (N+2))
    (best : ∀ j, (grid N d u η).piece θ j s ≤ (grid N d u η).piece θ i s) :
    |Real.log s - Real.log (node d u N i)| ≤ ρ := by
  let w := (u-d)/(N+1:ℝ)
  let κ := rate N u η
  let f (j : Fin (N+2)) := (grid N d u η).piece θ j s
  have step {j k : Fin (N+2)} (e : k.val = j.val+1) :
      f k - f j = κ*(s-node d u N k) + (θ k - θ j) := by
    simp only [f, piece, grid, offset, node, κ, e, Nat.cast_add, Nat.cast_one]
    ring
  have positive : 0 < w := div_pos (sub_pos.mpr hu) (by positivity)
  have lo : node d u N i - s < w/4 := by
    by_cases h : i.val = 0
    · simp only [node,h,Nat.cast_zero,zero_mul,add_zero]
      linarith only [hs.1,positive]
    let j : Fin (N+2) := ⟨i.val-1,by omega⟩
    have b : f j ≤ f i := best j
    have a : θ i - θ j < κ*w/4 := diff i j
    have l := step (j:=j) (k:=i) (by dsimp [j]; omega)
    apply lt_of_mul_lt_mul_left _ hk.le
    change κ*_ < κ*_
    linarith only [a,l,b]
  have hi : s - node d u N i < 5*w/4 := by
    by_cases h : i.val = N+1
    · have endnode : node d u N i = u := by
        rw [node,h,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
        ring
      linarith only [endnode,hs.2,positive]
    let j : Fin (N+2) := ⟨i.val+1,by omega⟩
    have b : f j ≤ f i := best j
    have a : θ i - θ j < κ*w/4 := diff i j
    have l := step (j:=i) (k:=j) rfl
    have hn : node d u N j = node d u N i + w := by
      simp only [node,j,Nat.cast_add,Nat.cast_one,w]
      ring
    rw [hn] at l
    apply lt_of_mul_lt_mul_left _ hk.le
    change κ*_ < κ*_
    linarith only [a,l,b]
  refine grid_log hd hs.1 (node_mem hu N i).1 hρ ?_
  change w < _ at fine
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [lo,hi,fine,positive]

theorem explicit_mesh (N : ℕ) {d u ρ η : ℝ}
    (hd : 0 < d) (hu : d < u) (hρ : 0 < ρ) (hη : 0 < η)
    (fine : (u-d)/(N+1:ℝ) < d*ρ/2)
    {θ : Fin (N+2) → ℝ} (small : ∀ i, |θ i| < room N d u η/8) :
    (grid N d u η).Valid d u ρ η θ := by
  let κ := rate N u η
  let R := room N d u η
  have hR : 0 < R := room_pos N hd hu hη
  have hU := hd.trans hu
  have hκ : 0 < κ := by unfold κ rate; positivity
  have hbudget : κ*(4*((N:ℝ)+3)*(u+1)) = η := div_mul_cancel₀ _ (by positivity)
  have ηR : R ≤ η := min_le_left _ _
  have kR : R ≤ κ*d := le_trans (min_le_right _ _) (min_le_left _ _)
  have wR : R ≤ κ*((u-d)/(N+1:ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have diff (i j) : θ i - θ j < R/4 := by
    linarith only [(abs_lt.mp (small i)).2,(abs_lt.mp (small j)).1]
  have limit (i : Fin (N+2)) : κ * (i.val+1:ℝ) * (u+1) < η/4 := by
    have bound : (i.val:ℝ)+1 < (N:ℝ)+3 := by exact_mod_cast (show i.val+1 < N+3 by omega)
    linarith only [hbudget,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left bound hκ)
      (by linarith : 0 < u+1)]
  constructor
  · intro i
    change κ * (i.val+1:ℝ) ∈ _
    have hp : 0 < κ * (i.val+1:ℝ) := by positivity
    exact ⟨hp,by linarith only [limit i, mul_pos hp hU, hη]⟩
  · intro i
    have hb := node_mem hu N i
    have e : 0 ≤ (d + node d u N i)/2 := by linarith only [hd,hb.1]
    have g : (d + node d u N i)/2 ≤ u+1 := by linarith only [hu,hb.2]
    have hp : 0 < κ * (i.val+1:ℝ) := by positivity
    change η/2 - κ * offset d u i + θ i ∈ _
    simp only [offset,← mul_assoc]
    constructor <;> linarith only [limit i, mul_nonneg hp.le e, mul_le_mul_of_nonneg_left g hp.le,
      ηR,hη,(abs_lt.mp (small i)).1,(abs_lt.mp (small i)).2]
  · intro i hi
    have one : 1 ≤ (i.val:ℝ) := by
      have : i.val ≠ 0 := fun e => hi (Fin.ext e)
      exact_mod_cast (show 1 ≤ i.val by omega)
    have e : offset d u (0 : Fin (N+2)) = d := by simp [offset,node]
    have a : 2*d ≤ offset d u i := by
      apply mul_le_mul (by linarith only [one]) _ hd.le (by positivity)
      linarith only [(node_mem hu N i).1]
    change η/2 - κ*offset d u i + θ i < η/2 - κ*offset d u (0 : Fin (N+2)) + θ 0
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left a hκ.le,diff i 0,kR,hR]
  · intro i s hs best
    exact close_node N hd hu hρ fine hs θ hκ
      (fun j k => by linarith only [diff j k,wR]) i best


/-- Actual bend value. -/
def value (θ : b.I → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b.piece θ i s

lemma piece_le_value (θ) (i) (s) : b.piece θ i s ≤ b.value θ s :=
  Finset.le_sup' (fun j => b.piece θ j s) (Finset.mem_univ i)

lemma exists_active (θ) (s) : ∃ i, b.value θ s = b.piece θ i s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b.piece θ i s)
  exact ⟨i, hi⟩

variable {b} {θ φ : b.I → ℝ}

lemma value_loss {s : ℝ} {i : b.I} (hi : b.value θ s = b.piece θ i s) :
    b.value θ s - b.value φ s ≤ θ i - φ i := by
  rw [hi]
  calc
    _ ≤ _ := sub_le_sub_left (b.piece_le_value φ i s) _
    _ = _ := by unfold piece; ring

lemma Valid.value_mem {d u ρ η s : ℝ} (h : b.Valid d u ρ η θ) (hs : 0 ≤ s) :
    b.value θ s ∈ Ioo 0 (η * (s + 1)) := by
  obtain ⟨i, hi⟩ := b.exists_active θ s
  rw [hi, mul_add, mul_one]
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (h.slope_mem i).1.le hs) (h.intercept_mem i).1,
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (h.slope_mem i).2.le hs)
      (h.intercept_mem i).2⟩

end Bend

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
