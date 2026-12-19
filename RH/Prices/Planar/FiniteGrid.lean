module
public import RH.Prices.Planar.FiniteSites

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Filter Set
open scoped Classical
noncomputable section

namespace FiniteRoutes

/-- The grid has (k+1)² points and lies in the lower left half-square. -/
abbrev Index (k : ℕ) := Fin (k+1) × Fin (k+1)

def node (k : ℕ) (i : Index k) : V :=
  ((i.1.val:ℝ)/(2*k),(i.2.val:ℝ)/(2*k))

def grid (k : ℕ) : Finset V := Finset.univ.image (node k)

lemma node_inside {k : ℕ} (hk : 0 < k) (i : Index k) : node k i ∈ U := by
  have hi (j : Fin (k+1)) : (j.val:ℝ)/(2*k) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*k)).mpr
    have lim : (j.val:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith only [lim]
  refine ⟨?_,?_,?_⟩
  · dsimp only [node]; positivity
  · dsimp only [node]; positivity
  · dsimp only [node]
    linarith only [hi i.1,hi i.2]

lemma grid_inside {k : ℕ} (hk : 0 < k) : ∀ x ∈ grid k, x ∈ U := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact node_inside hk i

private lemma round_coord {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    ∃ i : Fin (k+1), |(i.val:ℝ)/(2*k)-x| ≤ 1/(2*k) := by
  have kp : (0:ℝ) < 2*k := by positivity
  have top : (2*k:ℝ)*x ≤ (k:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 kp.le]
  have low := mul_nonneg kp.le hx.1
  let j := ⌊(2*k:ℝ)*x⌋₊
  have hj : j ≤ k := Nat.floor_le_of_le top
  have lo : (j:ℝ) ≤ 2*k*x := Nat.floor_le low
  have hi : 2*k*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_⟩
  change |(j:ℝ)/(2*k)-x| ≤ 1/(2*k)
  rw [div_sub' kp.ne',abs_div,abs_of_pos kp,div_le_div_iff_of_pos_right kp,abs_le]
  constructor <;> linarith only [lo,hi]

lemma Axes.near {D : Distance V} {a b h g : ℝ} (ax : Axes D g a b h)
    (hg : 0 < g) {r : ℝ} (hr : 0 ≤ r) {x y : V}
    (u : |x.1-y.1| ≤ r) (v : |x.2-y.2| ≤ r) :
    dist (embed a b h x) (embed a b h y) ≤ 4*r := by
  have ap : 0 < a := (half_pos hg).trans_le ax.ha
  have hp : 0 < h := (half_pos hg).trans_le ax.hh
  have small {w t : ℝ} (hw : |w| ≤ 1) (ht : |t| ≤ r) : |w*t| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans ht
  have l := small (show |a| ≤ 1 by simpa only [abs_of_pos ap] using ax.a1) u
  have m := small ax.q1 v
  have z := small (show |h| ≤ 1 by simpa only [abs_of_pos hp] using ax.h1) v
  have xlim : |(a*x.1-b*x.2)-(a*y.1-b*y.2)| ≤ 2*r := by
    rw [abs_le] at l m ⊢
    constructor <;> linarith only [l,m]
  have ylim : |h*x.2-h*y.2| ≤ r := by rwa [← mul_sub]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [GridApprox.pair_sq]
  change ((a*x.1-b*x.2)-(a*y.1-b*y.2))^2+(h*x.2-h*y.2)^2 ≤ (4*r)^2
  have lx := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr xlim
  have ly := (sq_le_sq₀ (abs_nonneg _) hr).mpr ylim
  rw [sq_abs] at lx ly
  linarith only [lx,ly,sq_nonneg r]

lemma Axes.round {D : Distance V} {a b h g : ℝ} (ax : Axes D g a b h)
    (hg : 0 < g) {k : ℕ} (hk : 0 < k) {x : V} (hx : Box x) :
    ∃ y : ↥(grid k), dist (embed a b h y) (embed a b h x) ≤ 2/(k:ℝ) := by
  obtain ⟨i,hi⟩ := round_coord hk hx.1
  obtain ⟨j,hj⟩ := round_coord hk hx.2
  refine ⟨⟨node k (i,j),Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩,?_⟩
  exact (ax.near hg (show 0 ≤ 1/(2*(k:ℝ)) by positivity) (x:=node k (i,j)) (y:=x) hi hj).trans_eq
    (by ring)
end FiniteRoutes
