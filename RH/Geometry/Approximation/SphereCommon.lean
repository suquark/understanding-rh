module
public import RH.Geometry.Approximation.SphereLists

/-! A single angular mesh, and a single positive guard, for the whole
finite list of translated radial kernels. -/
@[expose] public noncomputable section
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure Finset
namespace SphereGrid

def charge (Y : Plane) (w : ℝ) := |w| * (8*(5+16/‖Y‖))

lemma at_center {Y : Plane} {a w d δ : ℝ} {n : ℕ}
    (ha : 0 < a) (had : a ≤ d) (hy : w = 0 ∨ 4*d ≤ ‖Y‖)
    (hδ : δ ≤ a) (hY : ‖Y‖*δ ≤ a*a) (ha₁ : a ≤ 1) (hn : 0 < n) (m : Fine n δ) (P : Plane) :
    |w*bump d ‖P-Y‖ - w*table n (trial a d Y P)| ≤
      charge Y w * (2*a*buffer (a/4) P) := by
  rcases hy with rfl|hy
  · simp [charge]
  rcases le_or_gt ‖P‖ a with near|far
  · have l : 2*d ≤ ‖P-Y‖ := by
      have e := norm_sub_le P (P-Y)
      rw [sub_sub_cancel] at e
      linarith
    rw [bump_off (ha.trans_le had) l, sampled_zero hn d Y P near,mul_zero,sub_zero,abs_zero]
    have z : 0 ≤ buffer (a/4) P := (pays_buffer 1 (show 0 < a/4 by positivity)).isSum.nonneg P
    unfold charge
    positivity
  rw [← mul_sub,abs_mul,charge,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((trial_error ha had hy hδ hY ha₁ hn m P far).trans ?_)
    (abs_nonneg _)
  have k := buffer_bound (P:=P) (a:=a/4) (by linarith only [far])
  calc
    _ = 8*(5+16/‖Y‖) * (a*‖P‖) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left k ha.le]

/-- All centres use the same guarded directions before any point P
or other price test is chosen. We retain signed weights. -/
theorem shared {ι : Type} (I : Finset ι) (Y : ι → Plane) (w : ι → ℝ)
    {d t ε : ℝ} (hd : 0 < d) (ht : 0 < t) (he : 0 < ε)
    (hy : ∀ i ∈ I, w i = 0 ∨ 4*d ≤ ‖Y i‖) :
    ∃ (p k e : PL) (c : ℝ), IsSum p ∧ IsSum k ∧ Pays t e c ∧ c ≤ ε ∧
      ∀ P, |(∑ i ∈ I, w i * bump d ‖P-Y i‖) - (p P-k P)| ≤ e P := by
  let C := 1 + ∑ i ∈ I, charge (Y i) (w i)
  let S := insert (1:ℝ) (I.image fun i => ‖Y i‖)
  let U := S.max' (insert_nonempty ..)
  have hc : 0 < C := by unfold C charge; positivity
  have unit : 1 ≤ U := le_max' S 1 (mem_insert_self ..)
  have hu : 0 < U := zero_lt_one.trans_le unit
  obtain ⟨a,ha,ha₁,had,cost⟩ := small_scale ht (show 0 < 2*C by positivity) he hd
  let δ := a*a/U
  have pos : 0 < δ := div_pos (mul_pos ha ha) hu
  have id : U*δ = a*a := mul_div_cancel₀ _ hu.ne'
  have hδ : δ ≤ a :=
    calc
      _ ≤ U*δ := le_mul_of_one_le_left pos.le unit
      _ = a*a := id
      _ ≤ _ := mul_le_of_le_one_right ha.le ha₁
  have hY (i : ι) (hi : i ∈ I) : ‖Y i‖*δ ≤ a*a := by
    refine (mul_le_mul_of_nonneg_right ?_ pos.le).trans_eq id
    exact le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  let N := ⌈(16/δ)^2⌉₊
  let n := 2^Nat.clog 2 N
  have big : (16/δ)^2 ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide) N))
  obtain ⟨hn,fine⟩ := quadrature pos (hδ.trans ha₁) big
  have tab := Signed.sum I (f:=fun i P => w i * table n (trial a d (Y i) P))
    (fun i => (Signed.trial ha d _ n).mul _)
  obtain ⟨p,k,u,v,eq⟩ := tab
  have pay := (pays_buffer t (show 0 < a/4 by positivity)).smul (show 0 ≤ 2*C*a by positivity)
  refine ⟨p,k,_,_,u,v,pay,cost,?_⟩
  intro P
  rw [←eq,← sum_sub_distrib,PL.smul_apply]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi =>
    at_center ha had (hy i hi) hδ (hY i hi) ha₁ hn fine P).trans ?_)
  rw [←sum_mul]
  have z : 0 ≤ buffer (a/4) P := (pays_buffer 1 (show 0 < a/4 by positivity)).isSum.nonneg P
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (show 0 ≤ 2*a*buffer (a/4) P from mul_nonneg (by positivity) z)).trans_eq ?_
  unfold C
  ring

end SphereGrid
end
