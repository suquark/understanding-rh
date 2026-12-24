module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Planar.FiniteGrid

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Filter Set
open scoped Classical
noncomputable section

namespace FiniteRoutes

private lemma distance_error {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (bound : |x^2-y^2| ≤ t^2) : |x-y| ≤ t := by
  apply (sq_le_sq₀ (abs_nonneg _) ht).mp
  rw [sq_abs]
  apply le_trans _ bound
  rcases le_total x y with a|a
  · linarith only [mul_le_mul_of_nonneg_left a hx,neg_le_abs (x^2-y^2)]
  · linarith only [mul_le_mul_of_nonneg_left a hy,le_abs_self (x^2-y^2)]

private lemma pair_error {x y u v : Plane} {t : ℝ}
    (h : dist x u ≤ t) (k : dist y v ≤ t) : |dist x y - dist u v| ≤ 2*t := by
  have a := dist_triangle x u y
  have b := dist_triangle u v y
  have c := dist_triangle u x v
  have d := dist_triangle x y v
  rw [dist_comm v y] at b
  rw [dist_comm u x] at c
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d,h,k]

private lemma add_error {N k ε x y z : ℝ} (np : 0 < N) (kp : 0 < k)
    (big : 8*N ≤ k*ε) (mx : |x-y| ≤ ε/(2*N)) (my : |y-z| ≤ 2*(2/k)) :
    |N*x - N*z| ≤ ε := by
  rw [← mul_sub,abs_mul,abs_of_pos np]
  apply (mul_le_mul_of_nonneg_left (abs_sub_le x y z) np.le).trans
  have left := (le_div_iff₀ (show 0 < 2*N by positivity)).mp mx
  have right : N*|y-z| ≤ ε/2 := by
    rw [← mul_div_assoc] at my
    have aux := mul_le_mul_of_nonneg_left ((le_div_iff₀ kp).mp my) np.le
    apply le_of_mul_le_mul_right _ kp
    linarith only [aux,big]
  linarith only [left,right]

/-- Only the grid used by this trial needs the squared-distance bound. -/
structure MetricGrid {Ω : Type*} (F : Filter Ω) (d : Ω → Distance V) : Prop where
  pseudo : ∀ᶠ p in F, IsPseudo (d p)
  bound : ∀ k, 0 < k → ∀ x y : ↥(grid k), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ p in F, |d p x y ^ 2 - gram (d p) x y| ≤ ε

namespace MetricGrid
variable {Ω : Type*} {F : Filter Ω} {d : Ω → Distance V}
  (chart : MetricGrid F d)
  {g : ℝ} (hg : 0 < g) (wide : ∀ᶠ p in F, Wide (d p) g)
  {I : Type} [Fintype I] (u : I → GridApprox.Site) {ε : ℝ}
include chart hg wide

/-- The dilation and the finite grid can be chosen before the row. Only
the map from the requested sites to grid points depends on the row. -/
theorem place_grid (he : 0 < ε) {N k : ℕ} (np : 0 < N) (kp : 0 < k)
    (size : 64*radius u/g^2 ≤ (N:ℝ)) (fine : 8*(N:ℝ) ≤ (k:ℝ)*ε) :
    ∀ᶠ p in F, ∃ f : I → ↥(grid k), ∀ i j,
      |(N:ℝ)*d p (f i) (f j) - dist (GridApprox.position (u i)) (GridApprox.position (u j))| ≤ ε := by
  have nr : (0:ℝ) < N := by positivity
  have kr : (0:ℝ) < k := by positivity
  have test : ∀ᶠ p in F, ∀ x y : ↥(grid k),
      |d p x y ^ 2 - gram (d p) x y| ≤ (ε/(2*N))^2 := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    exact chart.bound k kp x y _ (by positivity)
  filter_upwards [chart.pseudo,wide,test] with p ps w t
  obtain ⟨a,b,h,ax⟩ := axes ps hg w
  choose f hf using fun i => ax.round hg kp (ax.box hg np size (le_radius u i))
  refine ⟨f,?_⟩
  intro i j
  rw [← ax.compare hg np]
  have hit := t (f i) (f j)
  rw [← ax.model] at hit
  exact add_error nr kr fine (distance_error (ps.nonneg ..) dist_nonneg (by positivity) hit)
    (pair_error (hf i) (hf j))

theorem place (he : 0 < ε) :
    ∃ (N : ℕ) (s : Finset V), 0 < N ∧ (∀ x ∈ s, x ∈ U) ∧
      ∀ᶠ p in F, ∃ f : I → ↥s, ∀ i j,
        |(N:ℝ)*d p (f i) (f j) - dist (GridApprox.position (u i)) (GridApprox.position (u j))| ≤ ε := by
  let N := ⌊64*radius u/g^2⌋₊+1
  let k := ⌊8*(N:ℝ)/ε⌋₊+1
  have size : 64*radius u/g^2 ≤ (N:ℝ) := by
    unfold N
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one (_ : ℝ)).le
  have fine : 8*(N:ℝ) ≤ (k:ℝ)*ε := by
    apply (div_le_iff₀ he).mp
    unfold k
    rw [Nat.cast_add ⌊8*(N:ℝ)/ε⌋₊ 1,Nat.cast_one]
    exact (Nat.lt_floor_add_one (_ : ℝ)).le
  have np : 0 < N := Nat.succ_pos _
  have kp : 0 < k := Nat.succ_pos _
  exact ⟨N,grid k,np,grid_inside kp,chart.place_grid hg wide u he np kp size fine⟩

end MetricGrid
end FiniteRoutes
