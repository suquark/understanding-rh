module
public import RH.Geometry.Approximation.SphereMass
public import RH.Geometry.Approximation.SphereCommon

/-! Assemble all retained centres before choosing the final price lists. -/
@[expose] public noncomputable section
open Real Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology
open BoseMeasure
namespace SphereGrid

private lemma buffer_sum {a : ℝ} (h : 0 < a) : IsSum (buffer a) :=
  (pays_buffer 1 h).isSum

def drawing (f : Plane → ℝ) (d s B : ℝ) (I : Finset Index) (P : Plane) :=
  B⁻¹ * ∑ i ∈ I, f (site s i) * bump d ‖P - site s i‖

variable {f : Plane → ℝ} {a d s B L τ M t : ℝ} {I : Finset Index}

lemma near_zero (h : ∀ P, ‖P‖ ≤ 2*a → f P = 0) (hd : 0 < d) (da : 2*d ≤ a)
    (P : Plane) (hp : ‖P‖ ≤ a) : drawing f d s B I P = 0 := by
  suffices z : ∀ i ∈ I, f (site s i)*bump d ‖P-site s i‖ = 0 by
    rw [drawing,Finset.sum_eq_zero z,mul_zero]
  intro i _
  rcases le_total (2*d) ‖P-site s i‖ with l|l
  · rw [bump_off hd l,mul_zero]
  have b := norm_sub_le P (P-site s i)
  rw [sub_sub_cancel] at b
  rw [h _ (by linarith),zero_mul]

lemma local_error (lip : ∀ P Q, |f P-f Q| ≤ L*‖P-Q‖)
    (hl : 0 < L) (hd : 0 < d) (hb : 0 < B) (I : Finset Index) (s : ℝ) (P : Plane) :
    |mass d s I P * f P - B*drawing f d s B I P| ≤ L*(2*d) * mass d s I P := by
  rw [drawing,←mul_assoc, mul_inv_cancel₀ hb.ne',one_mul,mass,
      Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rcases le_total (2*d) ‖P-site s i‖ with l|l
  · simp only [bump_off hd l,mul_zero,zero_mul,sub_zero,abs_zero];exact le_rfl
  have h := bump_pos hd (norm_nonneg (P-site s i))
  rw [mul_comm _ (f P),←sub_mul,abs_mul,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right ((lip _ _).trans (mul_le_mul_of_nonneg_left l hl.le)) h

lemma mass_error (hm : 0 < M) (hl : 0 < L) (hb : 0 < B) (ht : 0 < τ) (hi : τ ≤ 1)
    (P : Plane) (h : |f P| ≤ L*‖P‖) {m : ℝ} (h0 : 0 ≤ m)
    (hu : m ≤ (1+τ)*B) (hz : ‖P‖ ≤ M → (1-τ)*B ≤ m) :
    |(B-m)*f P| ≤ B*(τ*(L*‖P‖)+2*L*buffer (M/4) P) := by
  rw [abs_mul]
  rcases le_or_gt ‖P‖ M with small|big
  · have a : |B-m| ≤ B*τ := abs_le.mpr
      ⟨by linarith only [hu],by linarith only [hz small]⟩
    have hn : 0 ≤ buffer (M/4) P := (buffer_sum (by positivity)).nonneg P
    apply (mul_le_mul a h (abs_nonneg _) (by positivity)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by positivity) hn)) hb.le
  have l : |B-m| ≤ B := abs_le.mpr ⟨by nlinarith only [hu,mul_le_mul_of_nonneg_right hi hb.le],
    by linarith only [h0]⟩
  have g := buffer_bound (show 4*(M/4) ≤ ‖P‖ by linarith)
  apply (mul_le_mul l h (abs_nonneg _) hb.le).trans
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_of_le (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left g hl.le]))) hb.le

lemma draw_error (ha : 0 < a) (hl : 0 < L) (hb : 0 < B) (hm : 0 < M)
    (ht : 0 < τ) (hi : τ ≤ 1) (e : d = τ*a/4)
    (flat : ∀ P, ‖P‖ ≤ 2*a → f P = 0)
    (lip : ∀ P Q, |f P-f Q| ≤ L*‖P-Q‖)
    (k : ∀ P, mass d s I P ≤ (1+τ)*B ∧ (‖P‖ ≤ M → (1-τ)*B ≤ mass d s I P)) (P : Plane) :
    |f P - drawing f d s B I P| ≤
      ((4*L*τ) • buffer (a/4) + (2*L) • buffer (M/4)) P := by
  have hd : 0 < d := by rw [e];positivity
  rcases le_or_gt ‖P‖ a with l|l
  · rw [flat P (by linarith),near_zero flat hd (by nlinarith) P l,sub_zero,abs_zero]
    exact ((IsSum.add ((buffer_sum (by positivity : 0 < a/4)).smul (by positivity : 0 ≤ 4*L*τ))
      ((buffer_sum (by positivity : 0 < M/4)).smul (by positivity : 0 ≤ 2*L))).nonneg P)
  obtain ⟨u,v⟩ := k P
  have w : |f P| ≤ L*‖P‖ := by simpa [flat 0 (by simp;linarith)] using lip P 0
  have z : 0 ≤ mass d s I P := Finset.sum_nonneg fun _ _ => bump_pos hd (norm_nonneg _)
  have b := mass_error hm hl hb ht hi P w z u v
  have j := local_error lip hl hd hb I s P
  have j' : L*(2*d)*mass d s I P ≤ L*(τ*‖P‖/2)*(2*B) := by
    have m : 2*d ≤ τ*‖P‖/2 := by nlinarith
    have q : mass d s I P ≤ 2*B := by nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left m hl.le) q z (by positivity)
  apply le_of_mul_le_mul_left _ hb
  rw [PL.add_apply, PL.smul_apply, PL.smul_apply,←abs_of_pos hb,←abs_mul,abs_of_pos hb,
      show B * (f P-drawing f d s B I P) =
        (B-mass d s I P)*f P + (mass d s I P*f P-B*drawing f d s B I P) by ring]
  refine (abs_add_le ..).trans (le_trans (add_le_add b (j.trans j')) ?_)
  have a' := buffer_bound (show 4*(a/4) ≤ ‖P‖ by linarith)
  linarith only [mul_le_mul_of_nonneg_left a' (show 0 ≤ 2*B*L*τ by positivity)]

lemma outer {x : ℝ} (hx : 0 < x) (ht : 0 < t) :
    potential t (x/4) ≤ 4*t/x := by
  refine (log_cap ht (by positivity : 0 < x/4)).trans ?_
  refine (log_le_sub_one_of_pos (by positivity : 0 < 1+t/(x/4))).trans ?_
  field_simp;linarith

lemma final_cost (ha : 0 < a) (hl : 0 < L) (ht : 0 < t)
    {ε : ℝ} (he : 0 < ε) (hm : M = 64*L*t/ε) (hi : 0 < τ) (k : τ ≤ ε*a/(128*L*t)) :
    (4*L*τ)*(4*potential t (a/4)) + (2*L)*(4*potential t (M/4)) ≤ ε := by
  have hp : 0 < M := by rw [hm]; positivity
  calc
    _ ≤ 4*L*τ*(4*(4*t/a)) + 2*L*(4*(4*t/M)) := by
      gcongr
      · exact outer ha ht
      · exact outer hp ht
    _ ≤ ε/2 + ε/2 := by
      apply add_le_add
      · field_simp
        linarith only [(le_div_iff₀ (by positivity : 0 < 128*L*t)).mp k]
      · rw [hm];field_simp;norm_num
    _ = _ := add_halves ε

theorem ready_flat {f : PL} (hz : ∀ᶠ P in 𝓝 0, f P = 0) (ht : 0 < t) :
    ∀ ε : ℝ, 0 < ε → ∃ (p k e : PL) (c : ℝ),
      IsSum p ∧ IsSum k ∧ Pays t e c ∧ c ≤ 2*ε ∧ ∀ P, |f P - (p P-k P)| ≤ e P := by
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp hz
  let a := b/4
  have ha : 0 < a := by unfold a;positivity
  have z (P : Plane) (h : ‖P‖ ≤ 2*a) : f P = 0 := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right]
    unfold a at h;linarith
  obtain ⟨K,k⟩ := f.exists_lipschitz
  let L : ℝ := K+1
  have hl : 0 < L := by unfold L;positivity
  have lip (P Q : Plane) : |f P-f Q| ≤ L*‖P-Q‖ := by
    have h : |f P-f Q| ≤ (K:ℝ)*‖P-Q‖ := by
      simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs] using k.dist_le_mul P Q
    unfold L;linarith only [h,norm_nonneg (P-Q)]
  intro ε he
  let τ := min 1 (ε*a/(128*L*t))
  have hp : 0 < τ := by unfold τ; positivity
  have hi : τ ≤ 1 := min_le_left ..
  let M := 64*L*t/ε
  have hm : 0 < M := by unfold M;positivity
  let d := τ*a/4
  have hd : 0 < d := by unfold d;positivity
  have da : 2*d ≤ a := by unfold d;nlinarith
  obtain ⟨s,I,B,hB,H⟩ := normalized hd hp M
  have x := (pays_buffer t (show 0 < a/4 by positivity)).smul (show 0 ≤ 4*L*τ by positivity)
  have y := (pays_buffer t (show 0 < M/4 by positivity)).smul (show 0 ≤ 2*L by positivity)
  let w (i : Index) := B⁻¹ * f (site s i)
  have far (i : Index) (_ : i ∈ I) : w i = 0 ∨ 4*d ≤ ‖site s i‖ := by
    rcases le_or_gt ‖site s i‖ (2*a) with l|l
    · exact .inl (by simp only [w,z _ l,mul_zero])
    exact .inr (by linarith)
  obtain ⟨p,k',e,c,up,uk,pay,cost,err⟩ := shared I (site s) w hd ht he far
  refine ⟨p,k',_,_,up,uk,(x.add y).add pay,?_,?_⟩
  · have u := final_cost ha hl ht he (show M = 64*L*t/ε from rfl) hp (min_le_right ..)
    linarith only [u,cost]
  intro P
  have e' : |drawing f d s B I P - (p P-k' P)| ≤ e P := by
    simpa only [drawing,w,Finset.mul_sum,mul_assoc] using err P
  rw [PL.add_apply]
  exact (abs_sub_le _ (drawing f d s B I P) _).trans
    (add_le_add (draw_error ha hl hB hm hp hi rfl z lip H P) e')

end SphereGrid
end
