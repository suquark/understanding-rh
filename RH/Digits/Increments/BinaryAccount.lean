import RH.Digits.Increments.BinaryAccountShell
import RH.Digits.Depth.BinaryConvexPL

/-! Compare input and output after reflection and doubling. On one interval
of slopes the original depth cancels the whole charge. Only the two
remaining strips need a bound, uniform in their distance from the origin. -/
noncomputable section
open ArcCost
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace UniformDigits.BinaryAccount
open BinaryConvex BinaryProfile

/-- Actual input depth from the origin and a point at height at least B^5000. -/
def yRay (B : ℕ) : PL := ((B:ℝ)^5000 • (Pair.mk vertical 0).pl) ⊔ 0

theorem yRay_apply (B : ℕ) (P : Plane) :
    yRay B P = max ((B:ℝ)^5000*P 1) 0 := by
  simp [yRay, vertical, Pair.apply_def, plane_inner]

variable (B : ℕ) (hb : 16 ≤ B)
include hb

theorem horizontal : Horizontal (xProfile B hb) (yRay B) (gamma B) ((B:ℝ)^5000) :=
  ⟨gamma_pos B hb,one_le_pow₀ (base_one B hb),yRay_apply B,
    xProfile_bound B hb,xProfile_zero B hb,xProfile_congr B hb⟩

def credit := refund (xProfile B hb) ((B:ℝ)^5000)

private lemma credit_base (P : Plane) : credit B hb P ≤ base (xProfile B hb) P :=
  (Horizontal.refund_le P).trans (max_le le_rfl (mul_nonneg (by norm_num)
    (xProfile_nonneg B hb _)))


private lemma credit_zero (P : Plane) (off : P 0 ∉ Set.Icc (2:ℝ) 4) :
    credit B hb P ≤ 0 := by
  have h0 := (horizontal B hb).support ((2:ℝ)⁻¹ • P) (by
    rw [PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    simp only [Set.mem_Icc,not_and] at off
    rcases le_total (P 0) 2 with h|h
    · left; linarith
    · right; linarith [off h])
  exact (credit_base B hb P).trans_eq (by simp [base,h0])

private lemma credit_front (P : Plane) : credit B hb P ≤ gamma B * front (gamma B) P := by
  rw [front]
  split
  · exact (credit_base B hb P).trans ((horizontal B hb).base_cap P)
  · rename_i no
    by_cases active : P 0 ∈ Set.Icc (2:ℝ) 4
    · have x : 0 ≤ P 0 := by linarith [active.1]
      have y := (horizontal B hb).base_cap P
      rw [max_eq_left x] at y
      have r : 0 ≤ -P 1 := by
        linarith only [no,mul_nonneg (gamma_pos B hb).le x]
      have h := le_mul_of_one_le_left r (horizontal B hb).tall
      rw [mul_zero]
      apply max_le _ le_rfl
      exact sub_nonpos.mpr (le_trans (by linarith only [h,y,no]) (le_max_left ..))
    · simpa only [mul_zero] using credit_zero B hb P active

private lemma loss_nn (P : Plane) : 0 ≤ loss B hb P :=
  mul_nonneg (gamma_pos B hb).le
    (Set.indicator_nonneg (fun _ _ => missed_nn (gamma_pos B hb) _ _) _)

private lemma paid (P : Plane) (w : P ∈ wedge (gamma B) (atBase B hb).T)
    (hρ : radius (atBase B hb).T P = P 0/2) :
    credit B hb P + bonus B hb P ≤ min (paidDepth B hb P) (P 1) := by
  let p := atBase B hb
  have hr : 0 ≤ P 1 := le_trans (mul_nonneg (by have := gamma_pos B hb; positivity) w.1.le) w.2.1
  have cap := (horizontal B hb).base_cap P
  rw [max_eq_left w.1.le] at cap
  have low := (credit_base B hb P).trans cap
  change credit B hb P + saving B hb * (radius p.T ⁻¹' innerRange B hb).indicator
    (direction (gamma B) p.T) P ≤ _
  by_cases t : radius p.T P ∈ innerRange B hb
  · rw [Set.indicator_of_mem (show P ∈ radius p.T ⁻¹' innerRange B hb from t),direction,
      Set.indicator_of_mem w]
    rw [show radius p.T P = P 0/2 from hρ] at t
    exact le_min ((add_le_add (credit_base B hb P) le_rfl).trans
      (paid_saving B hb P t.1 t.2 (by linarith only [hr,w.2.1]) w.2.2.le))
      (by linarith only [w.2.1,hr,low,mul_le_mul_of_nonneg_right (saving_bounds B hb).2 w.1.le])
  rw [Set.indicator_of_notMem (show P ∉ radius p.T ⁻¹' innerRange B hb from t),mul_zero,add_zero]
  exact le_min ((credit_base B hb P).trans (paid_base B hb P)) (by linarith only [low,hr,w.2.1])

theorem combine (P : Plane) :
    (ringSet (atBase B hb).T).indicator (fun P => max (P 1 - paidDepth B hb P) 0) P ≤
    (ringSet (atBase B hb).T).indicator (fun P => max (P 1) 0) P - bonus B hb P +
      -credit B hb P + loss B hb P := by
  let p := atBase B hb
  by_cases w : P ∈ wedge (gamma B) p.T
  · have hρ : radius p.T P = P 0 / 2 := by
      have hr : 0 ≤ P 1 := le_trans (mul_nonneg (by have := gamma_pos B hb; positivity) w.1.le) w.2.1
      rw [radius, abs_of_pos w.1, abs_of_nonneg hr, max_eq_left]
      exact (div_le_iff₀ p.period).mpr (by linarith only [w.2.2,w.1])
    by_cases live : P ∈ ringSet p.T
    · rw [Set.indicator_of_mem live,Set.indicator_of_mem live]
      obtain ⟨a,b⟩ := le_min_iff.mp (paid B hb P w hρ)
      apply max_le <;> linarith only [a,b,le_max_left (P 1) 0,loss_nn B hb P]
    have outside : P 0 ∉ Set.Icc (2:ℝ) 4 :=
      fun e => live (by change radius p.T P ∈ Set.Icc 1 2
                        rw [hρ]; exact ⟨by linarith [e.1],by linarith [e.2]⟩)
    have off : P ∉ radius p.T ⁻¹' innerRange B hb :=
      fun e => live ⟨by linarith only [e.1,p.eta],by linarith only [e.2,p.eta]⟩
    have empty : bonus B hb P = 0 := by
      change saving B hb * (radius p.T ⁻¹' innerRange B hb).indicator _ P = _
      rw [Set.indicator_of_notMem off,mul_zero]
    rw [Set.indicator_of_notMem live,Set.indicator_of_notMem live,empty]
    linarith only [credit_zero B hb P outside,loss_nn B hb P]
  have zero : direction (gamma B) p.T P = 0 := Set.indicator_of_notMem w _
  have no : bonus B hb P = 0 := by
    change saving B hb * (radius p.T ⁻¹' innerRange B hb).indicator
      (direction (gamma B) p.T) P = 0
    unfold Set.indicator
    split <;> simp only [zero,mul_zero]
  have cover : credit B hb P ≤ loss B hb P := by
    by_cases inside : P 0 ∈ Set.Icc (2:ℝ) 4
    · unfold loss bandCost
      rw [Set.indicator_of_mem (show P ∈ (fun X : Plane => X 0) ⁻¹' Set.Icc (2:ℝ) 4 from inside)]
      change credit B hb P ≤ gamma B * (front (gamma B) P - direction (gamma B) p.T P)
      rw [zero,sub_zero]
      exact credit_front B hb P
    · exact (credit_zero B hb P inside).trans (loss_nn B hb P)
  rw [no,sub_zero,add_assoc]
  refine le_trans ?_ (le_add_of_nonneg_right (a:=_) (show 0 ≤ -credit B hb P + loss B hb P by linarith))
  exact Set.indicator_le_indicator (max_le_max (sub_le_self _ (paid_nonneg B hb _)) le_rfl)

theorem account :
    ∃ C D : ℝ, Allowance (fun P => max (xProfile B hb P - yRay B P) 0) C ∧
      Allowance ((rhoPL B hb ⁻¹' Set.Icc 1 (2:ℝ)).indicator
        (fun P => max (P 1 - paidDepth B hb P) 0)) D ∧
      C + D ≤ UniformPrice.c - (1/(B:ℝ)^60)*(1/(B:ℝ)^45)*
        (UniformPrice.c/2-6/(B:ℝ)^2) + 3/(B:ℝ)^120 := by
  have g := gamma_pos B hb
  obtain ⟨K,pair⟩ := (horizontal B hb).match_cost
  obtain ⟨C,D,input,ret,fee⟩ := pair.balance (sq_pos_of_pos g)
  have last := (((shell_price B hb).add ret.allow).add (strip_loss B hb)).weaken (combine B hb)
  refine ⟨_,_,input.allow,last,?_⟩
  change _ ≤ UniformPrice.c - gamma B*(atBase B hb).σ*
    (UniformPrice.c/2-6/(B:ℝ)^2) + 3/(B:ℝ)^120
  have e1 : 6/(B:ℝ)^2 = 6*(atBase B hb).η := by
    change 6/(B:ℝ)^2 = 6*(1/(B:ℝ)^2)
    ring
  have e2 : 3/(B:ℝ)^120 = 3*(gamma B)^2 := by rw [gamma]; ring
  rw [e1,e2]
  linarith only [fee]

end UniformDigits.BinaryAccount
