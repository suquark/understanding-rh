module
public import RH.Geometry.Approximation.SphereMesh
public import RH.Geometry.Approximation.SphereGuard

/-! Use the same two spherical coordinates and the same protected
threshold at every test point. The normalized difference is used only
for estimating the error, never for choosing the table. -/
@[expose] public noncomputable section
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace SphereGrid

lemma Fine.error {n : ℕ} {δ s t : ℝ} (m : Fine n δ) (hn : 0 < n)
    {f g e : Plane → ℝ} (hf : Mean f s) (he : Mean e t)
    (h : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u-v‖ ≤ δ → |f u-g v| ≤ e u) :
    |s - table n g| ≤ t := by
  have l := m.lower hn (hf.sub he) (g:=g) (fun u v a b c =>
    by linarith only [(abs_le.mp (h u v a b c)).2])
  have r := m.lower hn ((hf.add he).mul (-1)) (g:=fun v => -g v) (fun u v a b c =>
    by linarith only [(abs_le.mp (h u v a b c)).1])
  rw [show table n (fun v => -g v) = -table n g from by
    simp only [table,av,Finset.sum_neg_distrib,mul_neg]] at r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def displaced (a j : ℝ) (Y P v : Plane) := gate a (⟪Y,v⟫+j) ⟪P,v⟫

def trial (a d : ℝ) (Y P v : Plane) :=
  4*displaced a d Y P v - 3*displaced a 0 Y P v - displaced a (2*d) Y P v

lemma small_gate {P v : Plane} {a : ℝ} (hv : ‖v‖ ≤ 1) (hp : ‖P‖ ≤ a)
    (Y : Plane) (j : ℝ) : displaced a j Y P v = 0 := by
  have x := (abs_real_inner_le_norm P v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hp)
  unfold displaced gate
  split
  · rfl
  rename_i big
  apply posPart_eq_zero.mpr
  split <;> linarith only [abs_le.mp x, big]

lemma item {a j δ q : ℝ} {P Y Q : Plane} (ha : 0 < a) (hy : 0 < ‖Y‖)
    (hj : 2*|j| ≤ ‖Y‖) (hδ : δ ≤ a) (hY : ‖Y‖*δ ≤ a*a) (ha₁ : a ≤ 1)
    (hp : a < ‖P‖) (hQ : ‖Q‖ ≤ a) (hq : 0 ≤ q) (he : q*a = ‖P‖) (eq : q • Q = P) :
    ∃ E, Mean E ((5+16/‖Y‖)*a*‖P‖) ∧
      ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u-v‖ ≤ δ →
        |chord q (⟪P-Y,u⟫-j)⁺ (⟪Q-Y,u⟫-j)⁺ (⟪0-Y,u⟫-j)⁺ - displaced a j Y P v| ≤ E u := by
  obtain ⟨D,hd,dm⟩ := strip Y hy hj (show 0 < 2*a by positivity)
  have mean := (Mean.const (‖P‖*a + 4*a*‖P‖)).add (hd.mul (2*‖P‖))
  rw [show ‖P‖*a+4*a*‖P‖+2*‖P‖*(4*(2*a)/‖Y‖) = (5+16/‖Y‖)*a*‖P‖ by ring] at mean
  refine ⟨_,mean,?_⟩
  intro u v hu hv h
  have lip (A : Plane) : |⟪A,u⟫-⟪A,v⟫| ≤ ‖A‖*δ := by
    rw [←inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have at_most (A : Plane) : |⟪A,u⟫| ≤ ‖A‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  rw [inner_sub_left,inner_sub_left,inner_sub_left,inner_zero_left]
  simp only [← sub_add_eq_sub_sub,zero_sub]
  rw [show -⟪Y,u⟫-j = -(⟪Y,u⟫+j) by ring]
  have b : |(⟪Y,u⟫+j)-(⟪Y,v⟫+j)| ≤ a*a := by
    rw [add_sub_add_right_eq_sub]; exact (lip Y).trans hY
  exact gate_close ha hp.le (at_most P)
    ((at_most Q).trans hQ) hq he (by rw [←real_inner_smul_left,eq]) b
    (b.trans (mul_le_of_le_one_right ha.le ha₁))
    ((lip P).trans (mul_le_mul_of_nonneg_left hδ (norm_nonneg _))) (dm u)

theorem trial_error {a d δ : ℝ} {Y : Plane} {n : ℕ}
    (ha : 0 < a) (had : a ≤ d) (hy : 4*d ≤ ‖Y‖)
    (hδ : δ ≤ a) (hY : ‖Y‖*δ ≤ a*a) (ha₁ : a ≤ 1) (hn : 0 < n) (m : Fine n δ)
    (P : Plane) (hp : a < ‖P‖) :
    |bump d ‖P-Y‖ - table n (trial a d Y P)| ≤ 8*((5+16/‖Y‖)*a*‖P‖) := by
  have yp : 0 < ‖Y‖ := by linarith
  have pp := ha.trans hp
  have hd := ha.trans_le had
  let q := ‖P‖/a
  let Q := (a/‖P‖) • P
  have hs : ‖Q‖ ≤ a := by
    rw [show Q = (a/‖P‖) • P from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (div_mul_cancel₀ a pp.ne').le
  have hq : 0 ≤ q := by unfold q; positivity
  have eq : q • Q = P := by
    unfold Q q
    rw [smul_smul,show ‖P‖/a*(a/‖P‖)=1 by field_simp,one_smul]
  have near (X : Plane) (h : ‖X‖ ≤ a) : bump d ‖X-Y‖ = 0 := by
    apply bump_off hd
    have k := norm_sub_le X (X-Y)
    rw [sub_sub_cancel] at k
    linarith
  have c := local_average (0-Y) hd
  have value := ((local_average (P-Y) hd).sub c).sub
    (((local_average (Q-Y) hd).sub c).mul q)
  rw [near Q hs,near 0 (by simpa using ha.le),sub_self,mul_zero,sub_zero,sub_zero] at value
  have get (j : ℝ) (bound : 2*|j| ≤ ‖Y‖) := item ha yp bound hδ hY ha₁ hp hs hq
    (div_mul_cancel₀ _ ha.ne') eq
  obtain ⟨A,hA,a₀⟩ := get 0 (by simp)
  obtain ⟨B,hB,a₁⟩ := get d (by rw [abs_of_pos hd]; linarith)
  obtain ⟨C,hC,a₂⟩ := get (2*d) (by rw [abs_of_pos (by positivity)];linarith)
  have err := ((hA.mul 3).add (hB.mul 4)).add hC
  rw [show ∀ x : ℝ, 3*x+4*x+x=8*x by intro x;ring] at err
  refine m.error hn value err ?_
  intro u v hu hv l
  have z := abs_le.mp (a₀ u v hu hv l)
  have o := abs_le.mp (a₁ u v hu hv l)
  have w := abs_le.mp (a₂ u v hu hv l)
  simp only [chord] at z o w
  simp only [probe,trial,sub_zero] at *
  rw [abs_le]
  constructor <;> linarith only [z,o,w]

end SphereGrid
end
