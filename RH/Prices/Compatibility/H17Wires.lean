module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Compatibility.H17Choose

/-! The translated panel is fixed before the fee is read. The same
successful word serves the target, every wire and all prime requests. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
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

/-- The number of copies of each long bit. Its square is the length
of each coordinate of the translation box. -/
def weight (u mass edges : ℕ) := u*(Nat.log 2 mass + 1 + 8*edges) + 1
def length (u mass edges : ℕ) := weight u mass edges ^ 2

lemma setup {δ : ℝ} {m u : ℕ} (hm : 0 < m) (e : ℕ) (hd : 0 < δ) (cap : 1 ≤ (u:ℝ)*δ) :
    0 < length u m e ∧ log m + δ ≤ weight u m e *δ ∧
      weight u m e *(e:ℝ) ≤ length u m e*(δ/8) := by
  refine ⟨by unfold length weight; positivity,?_,?_⟩
  · have hb : (m:ℝ) < (2:ℝ)^(Nat.log 2 m+1) :=
      by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have t := Real.log_lt_log (Nat.cast_pos.mpr hm) hb
    rw [Real.log_pow] at t
    have hl : log 2 ≤ 1 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 m+1)) hl
    have a := mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 m+1))
    unfold weight
    push_cast at t b a ⊢
    linarith only [t,b,a,
      mul_nonneg (show 0 ≤ (u:ℝ)*e by positivity) hd.le]
  have h : 8*(e:ℝ) ≤ weight u m e * δ := by
    unfold weight
    push_cast
    linarith only [hd,mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) e),
      mul_nonneg (show 0 ≤ (u:ℝ)*((Nat.log 2 m:ℝ)+1) by positivity) hd.le]
  unfold length
  rw [Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (weight u m e))]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
end
