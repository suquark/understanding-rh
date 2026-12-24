module
public import RH.Geometry.Approximation.SphereMesh

/-! Replace the plane integral by a finite square lattice.
    Compare its mass near a site with its mass at the origin. -/
@[expose] public noncomputable section
open Real ArcCost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace SphereGrid

lemma bump_bound {d : ℝ} (hd : 0 < d) (P Q : Plane) :
    |bump d ‖P‖ - bump d ‖Q‖| ≤ 8*‖P-Q‖ := by
  have comp (X Y : Plane) : bump d ‖X‖ ≤ bump d ‖Y‖ + 8*‖X-Y‖ := by
    obtain ⟨f,a,b⟩ := local_average X hd
    obtain ⟨g,c,e⟩ := (local_average Y hd).add (Mean.const (8*‖X-Y‖))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
    apply b.compare e zero_le_one
    intro z hz
    apply (a z hz).compare (c z hz) (by positivity)
    intro θ _
    let u := unit z θ
    have h : |⟪X,u⟫-⟪Y,u⟫| ≤ ‖X-Y‖ := by
      rw [←inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (unit_norm ..))
    have v (x y c : ℝ) (h : |x-y| ≤ c) : probe d x ≤ probe d y + 8*c := by
      have t (m : ℝ) : |(x-m)⁺ - (y-m)⁺| ≤ c := by
        simp only [posPart_def,abs_eq_max_neg] at *
        grind
      have p := t 0
      rw [sub_zero,sub_zero] at p
      unfold probe
      linarith only [(abs_le.mp p).1,(abs_le.mp (t d)).2,(abs_le.mp (t (2*d))).1]
    exact v _ _ _ h
  have i := comp Q P
  rw [norm_sub_rev Q P] at i
  exact abs_le.mpr ⟨by linarith only [i],by linarith only [comp P Q]⟩

abbrev Index := ℤ × ℤ

def box (n : ℕ) : Finset Index :=
  Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n

def site (s : ℝ) (i : Index) : Plane := !₂[s*i.1,s*i.2]

lemma box_card (n : ℕ) : ((box n).card:ℝ) = (2*(n:ℝ)+1)^2 := by
  have e : ((n:ℤ)+1-(-(n:ℤ))).toNat = 2*n+1 := by omega
  rw [box,Finset.card_product,Int.card_Icc,e]
  push_cast
  ring

lemma box_subset {n m : ℕ} (h : n ≤ m) : box n ⊆ box m := by
  intro i hi
  simp only [box,Finset.mem_product, Finset.mem_Icc] at *
  omega

lemma site_sub (s : ℝ) (i k : Index) : site s (i-k) = site s i-site s k := by
  ext a;fin_cases a <;> simp [site,mul_sub]

lemma norm_small (P : Plane) {x : ℝ} (h : |P 0| ≤ x) (g : |P 1| ≤ x) :
    ‖P‖ ≤ 2*x := by
  have hx := (abs_nonneg _).trans h
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2*x)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  nlinarith only [sq_nonneg x,sq_le_sq.mpr (h.trans (le_abs_self _)),
    sq_le_sq.mpr (g.trans (le_abs_self _))]

lemma near {s : ℝ} (hs : 0 < s) (P : Plane) : ∃ k : Index, ‖P-site s k‖ ≤ 2*s := by
  have h (x : ℝ) : |x-s*⌊x/s⌋| ≤ s := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀' hs).mp (Int.floor_le _)))]
    linarith only [(div_lt_iff₀' hs).mp (Int.lt_floor_add_one (x/s))]
  refine ⟨(⌊P 0 / s⌋,⌊P 1 / s⌋), norm_small _ ?_ ?_⟩
  · simpa [site] using h (P 0)
  · simpa [site] using h (P 1)

lemma site_small {s : ℝ} (hs : 0 < s) {n : ℕ} {i : Index} (hi : i ∈ box n) :
    ‖site s i‖ ≤ 2*(s*n) := by
  have h (z : ℤ) (l : -(n:ℤ) ≤ z ∧ z ≤ n) : |s*z| ≤ s*n := by
    rw [abs_mul,abs_of_pos hs]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact abs_le.mpr ⟨by exact_mod_cast l.1, by exact_mod_cast l.2⟩
  simp only [box,Finset.mem_product, Finset.mem_Icc] at hi
  exact norm_small _ (by simpa [site] using h i.1 hi.1) (by simpa [site] using h i.2 hi.2)

lemma in_box {s : ℝ} (hs : 0 < s) {n : ℕ} {i : Index} (h : ‖site s i‖ ≤ s*n) :
    i ∈ box n := by
  have m (z : ℤ) (l : |s*z| ≤ s*n) : -(n:ℤ) ≤ z ∧ z ≤ n := by
    rw [abs_mul,abs_of_pos hs] at l
    obtain ⟨a,b⟩ := abs_le.mp (le_of_mul_le_mul_left l hs)
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  have b (j : Fin 2) := (PiLp.norm_apply_le (site s i) j).trans h
  simp only [box,Finset.mem_product, Finset.mem_Icc]
  exact ⟨m _ (by simpa [site] using b 0),m _ (by simpa [site] using b 1)⟩

end SphereGrid
end
