module
public import RH.Geometry.Approximation.SphereLattice

@[expose] public noncomputable section
open Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace SphereGrid

def mass (d s : ℝ) (I : Finset Index) (P : Plane) :=
  ∑ i ∈ I, bump d ‖P-site s i‖

variable {d s : ℝ} {n : ℕ} {I : Finset Index}

lemma shift_mass (d s : ℝ) (I : Finset Index) (P : Plane) (k : Index) :
    mass d s (I.image (·-k)) (P-site s k) = mass d s I P := by
  rw [mass,Finset.sum_image sub_left_injective.injOn,mass]
  simp only [site_sub,sub_sub_sub_cancel_right]

lemma mass_support (hd : 0 < d) (hs : 0 < s) {P : Plane} (h : ‖P‖ + 2*d ≤ s*n) :
    mass d s I P ≤ mass d s (box n) P := by
  let F (i : Index) := bump d ‖P-site s i‖
  have u : ∑ i ∈ box n, F i = ∑ i ∈ I ∪ box n, F i := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    refine bump_off hd (le_of_not_gt ?_)
    intro k
    apply hi
    apply in_box hs
    have l := norm_sub_le P (P-site s i)
    rw [sub_sub_cancel] at l
    linarith only [k,h,l]
  change ∑ i ∈ I, F i ≤ ∑ i ∈ box n, F i
  rw [u]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => bump_pos hd (norm_nonneg _))

lemma mass_origin (hd : 0 < d) (hs : 0 < s) (sn : 2*(s*n) = d) :
    (n:ℝ)^2*d ≤ mass d s (box (6*n)) 0 := by
  have l : (∑ _i ∈ box n, d/4) ≤ mass d s (box n) 0 := by
    apply Finset.sum_le_sum
    intro i h
    have b := (site_small hs h).trans sn.le
    rw [zero_sub,norm_neg,bump,ite_eq_left b]
    linarith
  rw [Finset.sum_const,nsmul_eq_mul,box_card] at l
  refine le_trans ?_ (le_trans l ?_)
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hd.le]
  exact Finset.sum_le_sum_of_subset_of_nonneg (box_subset (by omega : n ≤ 6*n))
    (fun _ _ _ => bump_pos hd (norm_nonneg _))

lemma mass_dist (hd : 0 < d) (hs : 0 < s) (sn : 2*(s*n) = d)
    {τ : ℝ} (ht : 0 < τ) (hn : 1 ≤ (n:ℝ)) (hn' : 1352 ≤ τ*(n:ℝ))
    {P : Plane} (hp : ‖P‖ ≤ 2*s) :
    |mass d s (box (6*n)) P - mass d s (box (6*n)) 0| ≤
      τ * mass d s (box (6*n)) 0 := by
  have e : |mass d s (box (6*n)) P - mass d s (box (6*n)) 0| ≤
      ∑ _i ∈ box (6*n), 16*s := by
    rw [mass,mass,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (bump_bound hd _ _).trans ?_
    rw [sub_sub_sub_cancel_right,sub_zero]
    linarith only [hp]
  rw [Finset.sum_const,nsmul_eq_mul,box_card] at e
  push_cast at e
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (mass_origin hd hs sn) ht.le))
  calc
    _ ≤ (13*n)^2 * (16*s) := by gcongr;linarith only [hn]
    _ = 1352*(n*d) := by rw [←sn];ring
    _ ≤ τ*n^2*d := by
      have t := mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ n*d)
      linarith only [t]
    _ = _ := by ring

/-- The same finite list and the same normalization work at all evaluation points.
    Only the lower bound is restricted to the chosen disk. -/
theorem normalized {τ : ℝ} (hd : 0 < d) (ht : 0 < τ) (M : ℝ) :
    ∃ (s : ℝ) (I : Finset Index) (B : ℝ), 0 < B ∧ ∀ P,
      mass d s I P ≤ (1+τ)*B ∧ (‖P‖ ≤ M → (1-τ)*B ≤ mass d s I P) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1+1352/τ)
  have h1 : 1 ≤ (n:ℝ) := by linarith [show 0 < 1352/τ by positivity]
  have h2 : 1352 ≤ τ*(n:ℝ) := (div_le_iff₀' ht).mp (by linarith)
  have hn0 : 0 < (n:ℝ) := by linarith
  let s := d/(2*n)
  have hs : 0 < s := by unfold s;positivity
  have sn : 2*(s*n) = d := by unfold s;field_simp
  obtain ⟨m,hm⟩ := exists_nat_gt ((M+2*d)/s)
  let J := box (6*n)
  refine ⟨s,box m,mass d s J 0,lt_of_lt_of_le (by positivity) (mass_origin hd hs sn),?_⟩
  intro P
  obtain ⟨k,hk⟩ := near hs P
  let Q := P-site s k
  have diff : |mass d s J Q - mass d s J 0| ≤ τ*mass d s J 0 :=
    mass_dist hd hs sn ht h1 h2 hk
  have eq : mass d s (box m) P ≤ mass d s J Q := by
    rw [←shift_mass _ _ (box m) P k]
    refine mass_support hd hs ?_
    push_cast
    nlinarith only [hk,sn,mul_le_mul_of_nonneg_left h1 hs.le]
  refine ⟨by linarith only [eq,(abs_le.mp diff).2],fun hp => ?_⟩
  have er : mass d s J Q ≤ mass d s (box m) P := by
    rw [←shift_mass _ _ J Q (-k),show Q - site s (-k) = P from by
      have r : site s (-k) = -site s k := by ext i;fin_cases i <;> simp [site]
      rw [r];unfold Q;abel]
    exact mass_support hd hs (by linarith only [hp,(div_lt_iff₀' hs).mp hm])
  linarith only [er,(abs_le.mp diff).1]

end SphereGrid
end
