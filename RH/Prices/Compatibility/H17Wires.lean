module
public import RH.Prices.Compatibility.H17Choose

/-! The translated panel is fixed before the fee is read. The same
successful word serves the target, every wire and all prime requests. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {E : Type} [Fintype E]
    (l : E → Plane × Plane) {B : Finset Plane}

lemma rational (n : ℕ) (rat : RationalSites B)
    (old : ∀ j, (l j).1 ∈ B ∧ (l j).2 ∈ B) :
    RationalSites (Finset.univ.image (shift l (n:=n))) := by
  intro x hx i
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
  choose A ha using fun e => rat (l e).1 (old e).1 i
  choose D hb using fun e => rat (l e).2 (old e).2 i
  refine ⟨∑ j, (w j).val*(D j-A j),?_⟩
  change (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (shift l w) = _
  rw [shift,map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_nsmul,step,map_sub]
  change (w j).val • ((l j).2 i - (l j).1 i) = _
  rw [ha,hb,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sub]

def weight (u mass : ℕ) := u*(Nat.log 2 mass + 1) + 1
def length (u mass edges : ℕ) := 4*u*weight u mass*edges + 1

lemma setup {δ : ℝ} {m u : ℕ} (hm : 0 < m) (e : ℕ) (hd : 0 < δ) (cap : 1 ≤ (u:ℝ)*δ) :
    0 < length u m e ∧ log m/2 + δ ≤ weight u m*δ ∧
      weight u m*(e:ℝ) ≤ length u m e*(δ/4) := by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · have hb : (m:ℝ) < (2:ℝ)^(Nat.log 2 m+1) :=
      by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have t := Real.log_lt_log (Nat.cast_pos.mpr hm) hb
    rw [Real.log_pow] at t
    have hl : log 2 ≤ 1 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 m+1)) hl
    have a := mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 m+1))
    rw [weight,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith only [t,b,a,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 m+1)]
  unfold length
  push_cast
  linarith only [hd,mul_le_mul_of_nonneg_right cap
    (show 0 ≤ (weight u m:ℝ)*e by positivity)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
end
