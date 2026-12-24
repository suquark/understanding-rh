import RH.Digits.Increments.BinaryAccountPair
import RH.Digits.Depth.BinaryConvexPL
import RH.Digits.Parameters.UniformPrice

/-! With x = log s and y = r/(2|P|), multiplying the price measure by s gives
ordinary area. The gain is on a rectangle. The lost parts of the strip
at the two ends have combined height at most 2γ. -/
noncomputable section
open ArcCost
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical RealInnerProductSpace
namespace UniformDigits.BinaryAccount
open BinaryConvex BinaryProfile

variable (B : ℕ) (hb : 16 ≤ B)
include hb

theorem gamma_T : 1 ≤ gamma B*((atBase B hb).T-1) := by
  have h := base_pos B hb
  change 1 ≤ 1/(B:ℝ)^60*((B:ℝ)^120-1)
  field_simp
  linarith only [slack (base_ge B hb) 60 120 (by decide),one_le_pow₀ (n:=60) (base_one B hb)]


lemma order : 2*gamma B ≤ (atBase B hb).T-1 := by
  have g := gamma_small B hb
  have p : 0 < (atBase B hb).T-1 :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (gamma_T B hb)) (gamma_pos B hb).le
  linarith only [g,gamma_T B hb,mul_le_mul_of_nonneg_right g p.le]

private lemma full_ring : Annulus (radius (atBase B hb).T) (fun P => max (P 1) 0) 1 := by
  refine ⟨Pieces.pl (rhoPL B hb),?_,vert_projection,
    fun _ => le_max_right .., fun r hr => rho_smul B hb r hr.le,?_,rho_cap B hb⟩
  · convert (Pieces.line vertical).sup (Pieces.const 0) using 1
    funext P; simp [plane_inner,vertical]
  · intro r hr P; simp [PiLp.smul_apply,mul_max_of_nonneg _ _ hr.le]

private lemma full_cap (P : Plane) (h : radius (atBase B hb).T P ≤ 2) :
    max (P 1) 0 ≤ 4*(atBase B hb).T := by
  have hp := (atBase B hb).period
  have u : |P 1| / (atBase B hb).T ≤ 4 := by
    unfold radius at h; linarith only [h,le_max_right |P 0| (|P 1| / (atBase B hb).T)]
  exact max_le ((le_abs_self _).trans ((div_le_iff₀ hp).mp u)) (by positivity)

private lemma gain_cap (P : Plane) :
    saving B hb * direction (gamma B) (atBase B hb).T P ≤ 1 * max (P 1) 0 := by
  rw [one_mul,direction]
  by_cases h : P ∈ wedge (gamma B) (atBase B hb).T
  · rw [Set.indicator_of_mem h]
    refine (mul_le_mul_of_nonneg_right (saving_bounds B hb).2 h.1.le).trans ?_
    linarith only [h.2.1,le_max_left (P 1) 0,le_max_right (P 1) 0]
  rw [Set.indicator_of_notMem h,mul_zero]; exact le_max_right ..

def innerRange := Set.Icc (1+3*(atBase B hb).η) (2-3*(atBase B hb).η)

def bonus (P : Plane) := saving B hb * bandCost (radius (atBase B hb).T)
  (direction (gamma B) (atBase B hb).T)
  (1+3*(atBase B hb).η) (2-3*(atBase B hb).η) P

omit hb in
private lemma log_est {e m : ℝ} (he : 0 < e) (hs : e ≤ 1/96)
    (hm : 1/2-e/2 ≤ m) :
    UniformPrice.c/2-6*e ≤
      (1-6*e) * ((Real.log (2-3*e)-Real.log (1+3*e))*m) := by
  have hc := UniformPrice.c_bounds
  have hp : 0 < 2-3*e := by linarith
  have htop : UniformPrice.c-Real.log (2-3*e) ≤ 2*e := by
    unfold UniformPrice.c
    rw [← Real.log_div (by norm_num) hp.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    nlinarith
  have hlow : Real.log (1+3*e) ≤ 3*e := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1+3*e)
  have hβ : 0 ≤ 1-6*e := by linarith
  have h1 : UniformPrice.c-11*e ≤ (1-6*e)*(Real.log (2-3*e)-Real.log (1+3*e)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show UniformPrice.c-5*e ≤ _ by
      linarith only [htop,hlow]) hβ)
    nlinarith only [mul_le_mul_of_nonneg_right hc.2.le he.le, sq_nonneg e]
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul h1 hm (by linarith) (by linarith))
  nlinarith only [mul_le_mul_of_nonneg_right hc.2.le he.le,sq_nonneg e]

theorem shell_price :
    Allowance (fun P => (ringSet (atBase B hb).T).indicator (fun X => max (X 1) 0) P - bonus B hb P)
      (UniformPrice.c - gamma B*(atBase B hb).σ*(UniformPrice.c/2-6*(atBase B hb).η)) := by
  let p := atBase B hb
  have sh := full_ring B hb
  have dh : Annulus (radius p.T) (direction (gamma B) p.T) (span (gamma B) p.T) :=
    ⟨sh.level, direction_pieces _ _, direction_area (gamma_pos B hb) (order B hb), direction_nn _ _,
      sh.stretch,direction_smul _ _,sh.top⟩
  have he := p.eta
  have hs : p.η ≤ 1/96 := eta_small B hb
  have net := sh.trim (a:=1) (d:=2) (b:=1+3*p.η) (c:=2-3*p.η) dh
    zero_lt_one (by linarith) (by linarith) (by linarith)
    (full_cap B hb) zero_le_one (saving_bounds B hb).1 (gain_cap B hb)
  simp only [one_mul,mul_one,Real.log_one,sub_zero] at net
  refine net.mono (sub_le_sub le_rfl ?_)
  have hm := span_lower (gamma_pos B hb) (gamma_T B hb)
  have small : 3*gamma B ≤ p.η := by
    have h := base_pos B hb
    change 3*(1/(B:ℝ)^60) ≤ 1/(B:ℝ)^2
    field_simp
    linarith only [slack (base_ge B hb) 0 58 (by decide)]
  have hlo := log_est he hs (show 1/2-p.η/2 ≤ span (gamma B) p.T by
    linarith only [hm,small])
  unfold saving beta
  rw [mul_assoc (gamma B * p.σ)]
  exact mul_le_mul_of_nonneg_left hlo (mul_nonneg (gamma_pos B hb).le (sigma_nonneg B hb))

def loss (P : Plane) :=
  gamma B * bandCost (fun X => X 0) (missed (gamma B) (atBase B hb).T) 2 4 P

theorem strip_loss : Allowance (loss B hb) (2*(gamma B)^2) := by
  let p := atBase B hb
  let g := gamma B
  have pos := gamma_pos B hb
  have bound (P : Plane) (h : P 0 ≤ 4) : missed g p.T P ≤ 4 := by
    apply le_trans (sub_le_self _ (direction_nn g p.T P))
    simp only [front]
    split <;> simp [h]
  have sh : Annulus (fun P => P 0) (missed g p.T) (1/2+height g-span g p.T) := by
    refine ⟨?_, missed_pieces _ _, missed_area pos (order B hb),missed_nn pos p.T,
      fun r _ P => by simp,missed_smul _ _,fun P h => ?_⟩
    · simpa only [axis_inner] using Pieces.line axis
    · exact (le_abs_self _).trans ((PiLp.norm_apply_le _ _).trans_eq h)
  have net := (sh.upper (a:=2) (b:=4) (by norm_num) (by norm_num) bound).scale pos.le
  rw [← Real.log_div (by norm_num) (by norm_num),show (4:ℝ)/2 = 2 by norm_num] at net
  refine net.mono ?_
  have w : 1/2+height g-span g p.T ≤ 2*g := by
    linarith only [span_lower pos (gamma_T B hb),(height_bounds pos.le).2]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le) pos.le) ?_
  have c := UniformPrice.c_bounds.2
  change _ ≤ 2*g^2
  have c' : Real.log 2 < 1 := c
  change g * (Real.log 2 * (2*g)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right c'.le (sq_nonneg g)]

end UniformDigits.BinaryAccount
